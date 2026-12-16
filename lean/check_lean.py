#!/usr/bin/env python3
"""Source inventory and remote, warning-strict export and replay for PersistentPhylogeny.

Static mode checks only the registered source contracts. It cannot establish proof
correctness, asymptotic complexity, or mathematical completeness of a manuscript.
"""

from __future__ import annotations

import argparse
import hashlib
import gzip
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAIN_MODULE = "PersistentPhylogeny.Audit"
LEGACY_TARGETS = (
    "PersistentPhylogeny.MainTheorem.theorem1_main",
    "PersistentPhylogeny.MainTheorem.theorem1_zero_root",
    "PersistentPhylogeny.MainTheorem.theorem1_full_polytime",
    "PersistentPhylogeny.MainTheorem.lemma2_main",
    "PersistentPhylogeny.MainTheorem.lemma3_main",
    "PersistentPhylogeny.MainTheorem.laminar_card_bound_main",
    "PersistentPhylogeny.MainTheorem.theorem4_main",
    "PersistentPhylogeny.MainTheorem.theorem4_close_main",
    "PersistentPhylogeny.MainTheorem.corollary6_main",
    "PersistentPhylogeny.MainTheorem.lemma7_main",
    "PersistentPhylogeny.MainTheorem.two_sweep_necessity_main",
    "PersistentPhylogeny.MainTheorem.prop74_4x3_main",
    "PersistentPhylogeny.MainTheorem.prop74_6x4_main",
    "PersistentPhylogeny.MainTheorem.shortcut_5x5_6x6_main",
    "PersistentPhylogeny.MainTheorem.infeasible_path_red123_main",
    "PersistentPhylogeny.MainTheorem.infeasible_H0_main",
    "PersistentPhylogeny.MainTheorem.activeCalls_exact_main",
    "PersistentPhylogeny.MainTheorem.Kk_feasible_all_k_main",
    "PersistentPhylogeny.MainTheorem.Jk_red123_infeasible_all_k_main",
    "PersistentPhylogeny.MainTheorem.exists_2cnf_majority_main",
    "PersistentPhylogeny.MainTheorem.three_arms_not_2cnf_main",
    "PersistentPhylogeny.MainTheorem.four_arms_helly_main",
    "PersistentPhylogeny.MainTheorem.spec_gate_rfl_theorem1",
    "PersistentPhylogeny.MainTheorem.spec_gate_rfl_lemma2",
    "PersistentPhylogeny.MainTheorem.spec_gate_rfl_lemma3",
    "PersistentPhylogeny.MainTheorem.spec_gate_rfl_theorem4",
    "PersistentPhylogeny.MainTheorem.spec_gate_rfl_corollary6",
    "PersistentPhylogeny.MainTheorem.nonvacuity_recognize_yes_and_no",
)
PINNED = {
    'PersistentPhylogeny/Algorithm.lean': '384145e3eb7a09f26f1831c3e0d98b9d3bb9f5abd20a709fec7c4596f002f79f',
    'PersistentPhylogeny/Closure.lean': '81b905726c17c47308e2811e6199eef8d45cd975d9e88f74091e8527ec028ffc',
    'PersistentPhylogeny/Components.lean': 'cf8fcaf5cf00c39ed70f39ccd71cf59061b202ebe3267c477e7ee40a6dc2ded0',
    'PersistentPhylogeny/Counterexamples.lean': '65eb3f568ec63c306cfe510c5e23fe1edb84b9c3fc8a649a06cb4e7bfe2f7408',
    'PersistentPhylogeny/Laminar.lean': '05d61fc0aab4f9a4f9157bcef1d00c10034279aa135c75c0f8df81353042d461',
    'PersistentPhylogeny/MainTheorem.lean': '8eac174602924333b03f9267f2d93c2dd6f05117803fd0999825448d594825a1',
    'PersistentPhylogeny/PairedColumns.lean': '2fd2bbfcc2ea65ccd6b340c1a60dd04e382b1f36dc1143c57a86ee35ee2a3f80',
    'PersistentPhylogeny/Spec.lean': '3865644314e918538560e50c3b7a2cdf7c068235bb677d81a96c67ea58b23f6f',
    'lean-toolchain': 'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
    'lake-manifest.json': '7370a4351ad8939e4924a97a267964dc0075127a5ae6ab5d0aadb8570f5567e4',
}

# (specification, source module, proof, SHA-256 of the whitespace-normalized proposition)
HEADLINES = {
    'theorem1_main': ('Theorem1Stmt', 'MainTheorem', 'MainTheorem.theorem1_main', 'c5fbe2bb9b1b4f41eed7c062a6c18647329099edf40d1e7e8c14f0eb414c62c9'),
    'theorem1_zero_root': ('Theorem1ZeroRootStmt', 'MainTheorem', 'MainTheorem.theorem1_zero_root', '8cb18514c5cff54e4943b9b0c212798ba3c325e45085bde1788e8f2626d1a299'),
    'theorem1_full_polytime': ('theorem1_full_polytimeStmt', 'MainTheorem', 'MainTheorem.theorem1_full_polytime', 'ff18eaed5ceb1504108f57bd8863ddfe049c134fa89a6d881989540cec708590'),
    'lemma2_main': ('Lemma2Stmt', 'MainTheorem', 'MainTheorem.lemma2_main', '52d08c16cad7ec4b3cc55bbb49883fd97932f8c6558e14d55c1e1764e9cdf834'),
    'lemma3_main': ('Lemma3Stmt', 'MainTheorem', 'MainTheorem.lemma3_main', 'b1de4deb74c59a4b8a5ff632da36000a0c29475290161e8a1e7d3d7fbf7fdf63'),
    'laminar_card_bound_main': ('laminar_card_bound_mainStmt', 'MainTheorem', 'MainTheorem.laminar_card_bound_main', '1291f67f6084e6b8aa13400371e0d1377fbc7fd1ad74d911e33de6309350ced5'),
    'theorem4_main': ('Theorem4Stmt', 'MainTheorem', 'MainTheorem.theorem4_main', '23d07f7ebde9d9183896f627f7afe5ad5dfbcbeb8f7e190e294a5d8a27049dee'),
    'theorem4_close_main': ('theorem4_close_mainStmt', 'MainTheorem', 'MainTheorem.theorem4_close_main', '2a1e9f3114521dd655074a67144c81413102cf810ad46677735fc0dfb883f2bf'),
    'corollary6_main': ('Corollary6Stmt', 'MainTheorem', 'MainTheorem.corollary6_main', 'afbba99d2a96fae7fe8aae327860acdb3be50370c0b3f3dc2ad2aba4024d433d'),
    'lemma7_main': ('lemma7_mainStmt', 'MainTheorem', 'MainTheorem.lemma7_main', '4e7f844a1a06e1b7481e2efa79afdb5e9749120ef734573d1d11532a39d7d35b'),
    'two_sweep_necessity_main': ('two_sweep_necessity_mainStmt', 'MainTheorem', 'MainTheorem.two_sweep_necessity_main', 'b12d7237d3f34239daec91ae72c5b8431130f07db492d9273ae05f45bae1d91a'),
    'prop74_4x3_main': ('prop74_4x3_mainStmt', 'MainTheorem', 'MainTheorem.prop74_4x3_main', '33232733489b85055953c09a5763246fdcce312d32f3e10c1a836f66ebdb1ce7'),
    'prop74_6x4_main': ('prop74_6x4_mainStmt', 'MainTheorem', 'MainTheorem.prop74_6x4_main', 'cf6183ff5698ff089851c6ed7e8e34224ded7ca308ab681226f2f3d35260fdb0'),
    'shortcut_5x5_6x6_main': ('shortcut_5x5_6x6_mainStmt', 'MainTheorem', 'MainTheorem.shortcut_5x5_6x6_main', '49f4204d059edd833cd6dad8ae4a7b6cde40660e9c9dfff55e336849f6d1e906'),
    'infeasible_path_red123_main': ('infeasible_path_red123_mainStmt', 'MainTheorem', 'MainTheorem.infeasible_path_red123_main', '75b675603e4e86516a782b2979c7313603462df44f74a44c2355fea3ea182815'),
    'infeasible_H0_main': ('infeasible_H0_mainStmt', 'MainTheorem', 'MainTheorem.infeasible_H0_main', '25c1bfe6ab050ece3154da1701ef1f6e9e3ce408b3576a41b9690f7e3c295726'),
    'activeCalls_exact_main': ('activeCalls_exact_mainStmt', 'MainTheorem', 'MainTheorem.activeCalls_exact_main', '099cb958b113574e9f6da1d4006ab89d5470bd0ba18e8e7083e7498cb791e8f7'),
    'Kk_feasible_all_k_main': ('Kk_feasible_all_k_mainStmt', 'MainTheorem', 'MainTheorem.Kk_feasible_all_k_main', '0d0e4387fc6d8f7c8ce22fb5d915ccfefd576e4bfbca3df48cdd2b819bdaef77'),
    'Jk_red123_infeasible_all_k_main': ('Jk_red123_infeasible_all_k_mainStmt', 'MainTheorem', 'MainTheorem.Jk_red123_infeasible_all_k_main', '62580e4e038ecdafd5652564a1b7067567c939477e9bd0dafd31cd8e3cc7c153'),
    'exists_2cnf_majority_main': ('exists_2cnf_majority_mainStmt', 'MainTheorem', 'MainTheorem.exists_2cnf_majority_main', '16da1b7115e44fcdf34623cf6bd16df8f3d8f86f09a8d9d333bfe1a2c5131133'),
    'three_arms_not_2cnf_main': ('three_arms_not_2cnf_mainStmt', 'MainTheorem', 'MainTheorem.three_arms_not_2cnf_main', '02e98fdf25cd5e63b9199a7023b45e2be532aa14b3d765541fc38327601cc8b4'),
    'four_arms_helly_main': ('four_arms_helly_mainStmt', 'MainTheorem', 'MainTheorem.four_arms_helly_main', '2a6509b2c11240194895f1f1bff6fa988aac705ef12c07e98ed2b4722e439fb1'),
    'nonvacuity_recognize_yes_and_no': ('nonvacuity_recognize_yes_and_noStmt', 'MainTheorem', 'MainTheorem.nonvacuity_recognize_yes_and_no', 'fcba90ba96fc3aca072503ec7c0ba6d45c6de09361aed1e7db0cbc5d77e88d6f'),
    'lemma5_i_components': ('lemma5_i_componentsStmt', 'Components', 'lemma5_i_components', '2135b0652ab3e368ff77123eb8aa160fc7fc3a81273724c4d495e8ea6f5fe66f'),
    'lemma5_ii_red': ('lemma5_ii_redStmt', 'Components', 'lemma5_ii_red', '594379fc23dce381733d1dbd26fd6125a8f99877738ed53751971eec625fac17'),
    'lemma5_ii_black': ('lemma5_ii_blackStmt', 'Components', 'lemma5_ii_black', '4152c70c579665d29daaaec9a77e1c041e14611b1057ca1c31a2504aca1bbf2c'),
    'lemma5_iii_full_gain': ('lemma5_iii_full_gainStmt', 'Components', 'lemma5_iii_full_gain', '65ea062bfa03bb706c1c439fdf07ceadf5843549ab591c656b0c1e70937b279b'),
    'lemma5_iv_local': ('lemma5_iv_localStmt', 'Components', 'lemma5_iv_local', 'd0ca5167b61eb0c84e354b0e076ddcc89bf09e5b5144cf4375a00b33c8cb6c0a'),
    'lemma5_iv_global': ('lemma5_iv_globalStmt', 'Components', 'lemma5_iv_global', '0846e6c4ddb85d983d12bb66a878bcf6ff68c848b7919671758753051c803377'),
    'forcing': ('forcingStmt', 'Hereditary', 'Hereditary.forcing', '43f514e3aca45c1265560215bd0888e41d353ca23382ffb99a7f2483b6084e39'),
    'interior_le': ('interior_leStmt', 'Hereditary', 'Hereditary.interior_le', '82548839f4645cb414b72d4fd6db07d4005827c09e35e87b85762f9dad529756'),
    'projected_pair': ('projected_pairStmt', 'Hereditary', 'Hereditary.projected_pair', 'e78e6d1dd345b7ec9184676d5103517ebe8c32ee49d92f397781f3a8ff263fc8'),
    'interior_union': ('interior_unionStmt', 'Hereditary', 'Hereditary.interior_union', 'ba06d9231d97880549ea7df71103d6e5bd8366551cdd839c50eee8bee76ce97e'),
    'extension_containment': ('extension_containmentStmt', 'Hereditary', 'Hereditary.extension_containment', '3e264206ff9095ed6aac0df0b9a54976f6855d9d7b96491d6b314948cf6c3202'),
    'extension': ('extensionStmt', 'Hereditary', 'Hereditary.extension', '7f3d4adbd6e9538fc94b76f9a301fa256de058ce41f2de69ab9ed498295ee453'),
    'pairwise': ('pairwiseStmt', 'Hereditary', 'Hereditary.pairwise', '021e9ff56db87fd9129054c0685d37ba35f6db36f382fbc576675a76aaf9f06c'),
    'nonhereditary': ('nonhereditaryStmt', 'Hereditary', 'Hereditary.nonhereditary', '3050298d45dde488e79651b92d0ca26b0938d298d3cc3f33e5013e85c89d186c'),
    'reconstruct': ('reconstructStmt', 'Reconstruction', 'Hereditary.reconstruct', 'ce9a53fe964765e8701bf36d15bb9f2d4d8620149432f16077785424416549ad'),
    'hereditary_pairs': ('hereditary_pairsStmt', 'Reconstruction', 'Hereditary.hereditary_pairs', '770cccb47701925dc7c83f1a8a82d63d6304bb08ced8a27b610bec4f183d8a34'),
    'short_list': ('short_listStmt', 'Offers', 'Hereditary.short_list', '4b44c40170e53afebc9716bdbaae90d0837130f12ab7ba47f2ebfb815bf90b00'),
    'linear_queries': ('linear_queriesStmt', 'Queries', 'Hereditary.linear_queries', 'd522150367dfdcf4c612f70d7b54c8cde9191d0d39e702c8e3ea0f855c99293d'),
    'reconstruction_queries': ('reconstruction_queriesStmt', 'OracleTree', 'Hereditary.reconstruction_queries', '4d166e993012028a83fda370a95d3e426f1647a38fa52f5c6c390ea9eb169452'),
    'synthesis': ('synthesisStmt', 'Uniform', 'Uniform.synthesis', 'fb96fb2e77a4ca889829d12a25267d27dfb68927540fe99b3ecc5945766b51cf'),
    'uniform_reconstruction': ('uniform_reconstructionStmt', 'Uniform', 'Uniform.uniform_reconstruction', '59c7a124d1dde04ecb278886f35744fe41bb947f0a17b2fc94661280b5733c8a'),
    'three_row_lower': ('three_row_lowerStmt', 'Decision', 'Hereditary.three_row_lower', 'a08a9dcf4f752831648003b40deb56e993153f0e9f3826746618b8244d72e05a'),
    'agree': ('agreeStmt', 'Decision', 'Decision.agree', '4b69c3ab53f216bc8dc55e74135e1e6eca8e0d1ef8fb1f99d1a1f0e2d8f5ff62'),
    'sensitive': ('sensitiveStmt', 'Decision', 'Decision.sensitive', '2599d8aea05b17317e3747b162153b501cd82dd697e54d9267a6cdf5349d33b9'),
    'connected_union': ('connected_unionStmt', 'Offers', 'Hereditary.connected_union', '2e8adda407858c65cf80eae052de018bcb517d6adda037c28c03df81c943780b'),
    'Trace.preserve': ('Trace.preserveStmt', 'Ordinary', 'Ordinary.Trace.preserve', 'a6aa7ea5d018e7ba97d224a20281f2310f871db7b999785a2784fc5a99a750d9'),
    'safety': ('safetyStmt', 'Ordinary', 'Ordinary.safety', 'ee83985598a6ca7f64ebb738563f64dd0f93db3de40f78130461ba2f3aa7f3e5'),
    'retry_iff': ('retry_iffStmt', 'Ordinary', 'Ordinary.retry_iff', '34b6d0a6b55380f94cd5663d9ed829280eeacd6288d6ffa0ae544cad092a89c8'),
    'full_retries': ('full_retriesStmt', 'Ordinary', 'Ordinary.full_retries', 'c700e3f6a6bf47f96952476b4a199fe4d502f7072f3881b9f875d5d221a7142a'),
    'branching': ('branchingStmt', 'Search', 'Search.branching', 'f84c9805edeff6d7bc4771fc1d7fb9712209bf09dca770f4cfc7cf2b9810ce7a'),
    'nondegenerate': ('nondegenerateStmt', 'Search', 'Search.nondegenerate', 'a894a57187bceda882606e3e89b119db9c1b08ec4c308eecca9d3629e0e8c504'),
    'split_example': ('split_exampleStmt', 'Search', 'Search.split_example', '655c68f0766f755649ae53d2a29c25e9de737f8c0b1987374ba68615711c4659'),
    'empty_active': ('empty_activeStmt', 'Search', 'Search.empty_active', '43f6d5b2563887a9096242a9417742679e224b18577173b49f84ee441f368145'),
    'shortcut': ('shortcutStmt', 'Search', 'Search.shortcut', 'e0eb0126ee598ee04559201ca5da4516ba5b27758f627c2f0c0e644244cfd288'),
    'transition_table': ('transition_tableStmt', 'Search', 'Search.transition_table', 'b766d7e4c6331a93c577367c8275b6fa0e18b1242662bad79713d7bf2dae8634'),
    'visits': ('visitsStmt', 'Search', 'Search.visits', 'e4e9b246f451d14daaaea14972e1bb26350febefe97c1e71ce81b3ea2326f17a'),
    'cap_orders': ('cap_ordersStmt', 'Search', 'Search.cap_orders', '3b242ee8944975ce343077027a535dfe0fea2f2581c0de2f7e4afba3a310c565'),
    'positive_first_trial': ('positive_first_trialStmt', 'Search', 'Search.positive_first_trial', 'e8c417b51dab8c7814f472c1743b53cb48c821c5df9123f4909169ad6802488d'),
    'batches_spec': ('batches_specStmt', 'Retries', 'Ordinary.batches_spec', 'fedbe1acab81d85e22759adca20604e97249f86a5deaae151343253957d5f646'),
    'candidate_spec': ('candidate_specStmt', 'Retries', 'Ordinary.candidate_spec', '317c5ff7dad9eb849e3c9bfb889be66e8e6ddd5b366485ce11aba384b22575f0'),
    'enumerate_spec': ('enumerate_specStmt', 'Retries', 'Ordinary.enumerate_spec', '988b27a97dfb86f22d27685b6cd997f6fac5fb0670e702a3545d2611709b849d'),
    'executable_retries': ('executable_retriesStmt', 'Retries', 'Ordinary.executable_retries', '386b1fbe7c7ad82c0356e747dd0a5b4cebcbb466d4d63e8d7a8dd73fe1645958'),
    'layer_cells': ('layer_cellsStmt', 'PackedSearch', 'Search.layer_cells', '612fe5f5485f413398fa625bd126c2329fc1a3735860049871f83c6f9521c8ef'),
    'packed_input': ('packed_inputStmt', 'PackedSearch', 'Search.packed_input', 'e34250b863f0e1330b8de5fadb2ad6211de67f674ac8c78b0352d396cdc27455'),
    'matrix_calls': ('matrix_callsStmt', 'PackedSearch', 'Search.matrix_calls', 'b4ec44d2b0e3f5a6ec9111d8d5bff18967c58184295be876719247ce5547c527'),
    'matrix_recurrence': ('matrix_recurrenceStmt', 'PackedSearch', 'Search.matrix_recurrence', '0f67d187a62b3be097ebbdca1301e731d51ad675d7a89851322471d5ec9af547'),
    'arms_ok': ('arms_okStmt', 'Projections', 'Blocks.arms_ok', 'f2c158914f5319e01152b434f5b3297ac4d45b61765828bb5f440b97300cfdb5'),
    'arms_count': ('arms_countStmt', 'Projections', 'Blocks.arms_count', '90a49f6976c8ce13cc939c27a15bdf618b60580c7f78297e485f59d46ac27573'),
    'arms_table': ('arms_tableStmt', 'Projections', 'Blocks.arms_table', 'cf751a09da9e36b5b0fb4dd107994cf763d2e9a26042baa997f4160da9c0d7cb'),
    'loss_projection': ('loss_projectionStmt', 'Projections', 'Blocks.loss_projection', '5a269dbd7d07a377d54cb32493ca349a16c7ea119153ea8ec2bb916d9c43af5c'),
    'gain_projection': ('gain_projectionStmt', 'Projections', 'Blocks.gain_projection', '37b22a5d911da8f73c841f8a6f665e6cfbf14e6eb7e7f7cf5a264770ddf6c71c'),
    'negative_projection': ('negative_projectionStmt', 'Projections', 'Blocks.negative_projection', '513ecd39ebe22e5a8dc4b67bd8b20862d97941b31dd9ed5bf7e6b745b8b43eff'),
    'obstructions': ('obstructionsStmt', 'Projections', 'Blocks.obstructions', 'c921f000e12c9fdb0cad7a42e85ae37b8ac647f65d53924ab52eb56b9a82c795'),
    'zero': ('zeroStmt', 'UnitBudget', 'UnitBudget.zero', '0c12524c65239be21423e3e84f47185e41cf53de3e44c7e214c2ebb4a0b6e7e3'),
    'request_iff': ('request_iffStmt', 'UnitBudget', 'UnitBudget.request_iff', '7d233827805afe4884e3c1b4fbb1aa008da9d74b933b16e6509a768d1c300e8c'),
    'quadratic': ('quadraticStmt', 'UnitBudget', 'UnitBudget.quadratic', 'af7af8d38f0e2211d914de8efd7d6df1c7a94b8b8a81213d183dafd26568291c'),
    'unit': ('unitStmt', 'UnitBudget', 'UnitBudget.unit', '8812bdd0eae705d1502ef3d0d61ca50cc13b0e61a7ed9843617479d315fa3f51'),
    'cap_down': ('cap_downStmt', 'UnitBudget', 'UnitBudget.cap_down', 'a6b344c379cd7fad4802dcb639f26f0d7e2a58afc6d2e6ebe577095334712948'),
    'some_trial': ('some_trialStmt', 'Greedy', 'Greedy.some_trial', 'e716c76f680c95c8b791565462aef7f4f263cac55fc7d6cce483e284714e2309'),
    'retire': ('retireStmt', 'Greedy', 'Greedy.retire', '5b8052d946e805be7b1d87af3df05e5f557680a9a01e66794410057070bff7c4'),
    'loop_spec': ('loop_specStmt', 'Greedy', 'Greedy.loop_spec', '2f21561f271dc5fe13a56877e5ffe5666cbfabbec052fab456a634df9f2bec71'),
    'recognize_caps': ('recognize_capsStmt', 'Greedy', 'Greedy.recognize_caps', '9b25bc2e4ec098274271d554df2465f5db5fbc4906ea24047caf800b4e5840e7'),
    'sweeps_spec': ('sweeps_specStmt', 'Sweeps', 'Sweeps.sweeps_spec', 'cdb4b343b798010f2d8c4841d1cea248e72322f2e474a4ec3bd074043be84a46'),
    'check_spec': ('check_specStmt', 'Sweeps', 'Sweeps.check_spec', 'dac6a65a06446a06423c47039f5e2e30e47e531e55d8e135c13e1297241a6c5a'),
    'retire_spec': ('retire_specStmt', 'BudgetWork', 'BudgetWork.retire_spec', '8120ad5d0059a4f12fcad486e9176c925ff37d2aa224fb54a8aaaf48a0e7b6c7'),
    'pairs_spec': ('pairs_specStmt', 'BudgetWork', 'BudgetWork.pairs_spec', 'c34b863c1ce008330436896904e9e7cd482c4ced42d1bfc992e6c665e9c42d48'),
    'polynomial_scans': ('polynomial_scansStmt', 'BudgetWork', 'BudgetWork.polynomial_scans', 'bb6852da5760583fb00045dfeea610a8f72729eedbdcaf41a1b2a6e4249f45f8'),
    'buffer_spec': ('buffer_specStmt', 'Buffered', 'Elimination.buffer_spec', '3d5a7666fd2625c07aa8132c14ad716dcc5980a5c65df4ad833ef0334bd25373'),
    'buffered_eq': ('buffered_eqStmt', 'Buffered', 'Elimination.buffered_eq', 'b9072d7af97a28d49ef050d600d12d0d909aa0bd314eab4f0a373c7c2e9a7a39'),
    'buffered_spec': ('buffered_specStmt', 'Buffered', 'Elimination.buffered_spec', '7da4164a32a0f3eeb1382dc75202d7c35e3173531f8df3516e6ea39a230e11dc'),
    'small_correct': ('small_correctStmt', 'SmallBudget', 'SmallBudget.small_correct', '28f6a0d667fdf03614825f29159b179f254397b3c968de481cc6b205c672d69e'),
    'sweep_spec': ('sweep_specStmt', 'Minimize', 'Minimize.sweep_spec', 'ba807f0b50c4e6c2ef3e53ca3a9e11bdf4f3d912f67543f310ba8547f956988a'),
    'trial_spec': ('trial_specStmt', 'Minimize', 'Minimize.trial_spec', 'd5118d21f7d45d2dec708694d54096d47018515f3168466c9e776ace1c96bb4b'),
    'build_spec': ('build_specStmt', 'Minimize', 'Minimize.build_spec', '53156b87b3366bd801c963ffacca5746ca72e30848f9e3fba4aed97f1a786a0f'),
    'compile_correct': ('compile_correctStmt', 'Elimination', 'Elimination.compile_correct', '2d6e324fc20e55b282e8af2bf2ace26f12ec0bd4b3a35d6f1b0653a399423a32'),
    'eliminate_iff': ('eliminate_iffStmt', 'Elimination', 'Elimination.eliminate_iff', '7ff0cfcd9bbd18ec22d6eed542e5c8ee38c7582fd197c3a950180b0aa7243898'),
    'solve_correct': ('solve_correctStmt', 'Elimination', 'Elimination.solve_correct', '850340a5b3d0774870f742dca3ba82b7698bb4ac9b6a8529beac36dbd43b5723'),
    'gate_count': ('gate_countStmt', 'Elimination', 'Elimination.gate_count', 'b186d6fc6bd3583692c7dd5ceca6013625e70cf0ed6301ec44d3a7574551b775'),
    'budget_one': ('budget_oneStmt', 'Elimination', 'Elimination.budget_one', 'aefd9d95fc9c4deffa2d20b814f2b859afe9b5220f175623b332943971a9df95'),
    'perfect': ('perfectStmt', 'Matching', 'Matching.perfect', '81a53c44a30e03d5e430417133638c1444c23df9492f262dd936e4884fd44527'),
    'forward': ('forwardStmt', 'Matching', 'Matching.forward', '2c235145881bffa7b899134524d4414a89f4b8def0da6294e004557f2cf19e3c'),
    'reverse': ('reverseStmt', 'Matching', 'Matching.reverse', 'cb8fe985daf85c8bf808a6ca43e525ea951f4c58391c7457a535bd70c12c3dac'),
    'cell_spec': ('cell_specStmt', 'Matching', 'Matching.cell_spec', 'b14cb897001faad7d0cbc1f0a819a7024b15d072f769f83d6fe79a31a44f182c'),
    'reduction': ('reductionStmt', 'Matching', 'Matching.reduction', 'b095c43f27734b60bf60abf60faef98d9f11c058124e8fa641a919bdc89a6c60'),
    'binary_supports': ('binary_supportsStmt', 'Matching', 'Matching.binary_supports', 'c46e6e29c469da488f11fb8a8c3304a4e898f1ca1016769a3865e7eb3925663b'),
    'dense_work': ('dense_workStmt', 'Matching', 'Matching.dense_work', '33e6b93e6688cab16c582471fbd4f8af01c03155fca8d54a5bf20ef702931c38'),
    'multiplicity': ('multiplicityStmt', 'Matching', 'Matching.multiplicity', '6bf4081111c0c1c1e1191aaa834d80656ddffb0d22bb391a6d75a97a07629850'),
    'dimensions': ('dimensionsStmt', 'Matching', 'Matching.dimensions', 'a76ed479fe19b998e323b3591cd1ba44da74a6c1c7ee78e0ffb88be16a2a012b'),
    'distinct': ('distinctStmt', 'Joint', 'Joint.distinct', 'dc59994ee1644f01b524cb1b529607bfe24c0e35c04978928c7bb5a50c2c2981'),
    'realize': ('realizeStmt', 'Joint', 'Joint.realize', 'd88bf523d7564f3cfdd6c0964479027f2053446133ba554de939dfe02c62044e'),
    'antichain': ('antichainStmt', 'Joint', 'Joint.antichain', '00f4fc739ae6d3a68f9ecd9bcc044bb57a4dc2c15be8309ef57aa7ba7e14e895'),
    'adversary': ('adversaryStmt', 'Joint', 'Joint.adversary', 'b8b06fa647972dc394fb671c0f4fb6d7d18364bca05220781c4595edd6e49e69'),
    'trim_correct': ('trim_correctStmt', 'Intervals', 'Intervals.trim_correct', '07c91f351cc152edc3b39172309b15e8346b7a63157f143a79c2e1aace2a899d'),
    'difference': ('differenceStmt', 'Intervals', 'Intervals.difference', '7eee01f7c62c151f2cbddab478fae7cd6919d05a47f2dedc9e292c2ef1900fbe'),
    'two_runs': ('two_runsStmt', 'Intervals', 'Intervals.two_runs', '77e27cb8c7315c17ab0dcadda4b9e6b16ecfd257b6e63b39708f82d6d3ac7705'),
    'halve_spec': ('halve_specStmt', 'Intervals', 'Intervals.halve_spec', '6514cfed7fc3b81fc95fa215a5a1e73bf5412365c1add21b9fb57ccbe3665f8c'),
    'prefix_result': ('prefix_resultStmt', 'Intervals', 'Intervals.prefix_result', '038bb60b25d14e9c3a8b70df83ce855a085db05cea03b01f0b571d9e707e9770'),
    'label_prefix': ('label_prefixStmt', 'Intervals', 'Intervals.label_prefix', 'c295641036f0b7e05227f424dc125c57b67e2f5b579f5d21c7939cd2fe5c6766'),
    'verify_spec': ('verify_specStmt', 'Certificates', 'Certificates.verify_spec', '9665f3321a21b46baa5038d09e5a9487491f1a53c3d4f9b488cd95902bedd34a'),
    'certificate': ('certificateStmt', 'Certificates', 'Certificates.certificate', '0537778f0cae793bbb1c39cb8839dce6d8c93a93e2acf31236cb1e6dcaacdd36'),
    'matching_certificate': ('matching_certificateStmt', 'Certificates', 'Certificates.matching_certificate', 'da3d0486c32184c48cf224e24f8e3d26a600949459ca41bc9739a4e378d5d5cc'),
    'encoding': ('encodingStmt', 'Prefix', 'Intervals.encoding', '096b13d6cdec9f72b7b1d1676a69781053052bc91e929b96b42e31f66e4d09ea'),
    'select_correct': ('select_correctStmt', 'Prefix', 'Intervals.select_correct', '579a5ff80990cc861d681ee4fa6e4955f42a9135cd96aacee977d51514f8bc3d'),
    'traffic': ('trafficStmt', 'Transport', 'Transport.traffic', '6eeca0ff1656af0154b0ad1db4bb739446acee7d2ca10676bef84b4a7ae705ef'),
    'wire_bound': ('wire_boundStmt', 'Transport', 'Transport.wire_bound', 'a5db637b82241ed1558a95f706626cd0a62ef5f8bb645563974bbbdc71eec74c'),
    'holes_iff': ('holes_iffStmt', 'RankScan', 'Intervals.holes_iff', 'dd8510d41b6039deb0123e6e8bf28ab4bf4787a2efa86ded3a02f93d81df9fb9'),
    'inspect_spec': ('inspect_specStmt', 'RankScan', 'Intervals.inspect_spec', '03d9672d01b873fc26fe45d4319cc0ad5f5874fa5206730e642e27e0c06047f1'),
    'order_check': ('order_checkStmt', 'RankScan', 'Intervals.order_check', '81d1b68b7fd7c41f2c3e6b4cc41ea1f7296d08615d09d2fcd7547acf0447f551'),
    'decode_layers': ('decode_layersStmt', 'NegativeLayers', 'Search.decode_layers', '75e48ef106a0a6f482965ef2ba8f5554ac59931ed32dd6808e5ece11130c7562'),
    'cycle_impossible': ('cycle_impossibleStmt', 'NegativeLayers', 'Search.cycle_impossible', '44fd35bbea4ddd88b828d556364fb3535345c2df2b4988df74553aded583e127'),
    'cycle_calls': ('cycle_callsStmt', 'NegativeLayers', 'Search.cycle_calls', '7a79763de302cfaf0b06441e45a36f50a4eb0303969ed7ae3a7e05543b417a2c'),
    'cycle_recurrence': ('cycle_recurrenceStmt', 'NegativeLayers', 'Search.cycle_recurrence', '5c5ac099e488b3062ffdced2e75c53b047c5cc9a9cc0beb1a96febc62db40f02'),
    'sizes': ('sizesStmt', 'Encoding', 'Encoding.sizes', '66a591d155a077400531ea711a0f779546722ff8e2d8c62df32eace726685aef'),
    'encode_spec': ('encode_specStmt', 'Encoding', 'Encoding.encode_spec', '67848aecf9691315c1857cc1ee1b86ef49c1c214b764fd6982a402b60973e13d'),
    'encoded_reduction': ('encoded_reductionStmt', 'Encoding', 'Encoding.encoded_reduction', '21780de9eac999276144c6979a4464fd2ee275deeeafdc217e3d871de594cc14'),
    'inactive_projection': ('inactive_projectionStmt', 'Order', 'Intervals.inactive_projection', 'b85be0833bdb8929103cb274cc60728289beac9bdd354b4c648faf3c00d3a9e4'),
    'one_call': ('one_callStmt', 'Order', 'Intervals.one_call', '87f3bf475170f7cd4910e9e9d1b82d016961ac4c1245f3cd48f521fb88eb5154'),
    'rectangle': ('rectangleStmt', 'CellProbes', 'Probes.rectangle', '52191c84fa1671986f50ecd2363ae255893e9b238aa1a9252b4ffbc73b28058a'),
    'cell_lower': ('cell_lowerStmt', 'CellProbes', 'Probes.cell_lower', '4212639f5d5a1580a166c1b2b63316066b68d7a19b4970024083c0d76cf42633'),
    'direct_offers': ('direct_offersStmt', 'DirectOffers', 'Direct.direct_offers', 'a4051ee2fff2577f1f08ff2c0db5ddd2bd315bb19f4ca903cd9ac683ffe66792'),
    'plan_spec': ('plan_specStmt', 'Queries', 'Hereditary.plan_spec', 'f23ae917453baa6b1aecf599a0eacd36c876007b8c68d7f522299bd18c3eeb4e'),
    'direct_solver': ('direct_solverStmt', 'Direct', 'Direct.direct_solver', '4e16d69a2778428d992d78cfedac5cf97488b879c7e7232f6c452a89e2994010'),
    'direct_reconstruction': ('direct_reconstructionStmt', 'Uniform', 'Uniform.direct_reconstruction', 'ddb6238a7f44b7c770624756a6150b15ea24ab4f78a1102f5bfd918bfa031726'),
    'flat_visit': ('flat_visitStmt', 'FlatRetries', 'Search.flat_visit', '069f6b0d75a6bbf0436e4e83dd0c84a9d9323524534631787b989f1c836a1770'),
    'ordinary_seed_count': ('ordinary_seed_countStmt', 'FlatRetries', 'Search.ordinary_seed_count', 'a5a4f97ba38f57571ad02bc77ca6c3430d69bb979c81957d4c1ae17d01cea6da'),
    'ordinary_cycle_count': ('ordinary_cycle_countStmt', 'FlatRetries', 'Search.ordinary_cycle_count', '47178edbd39b9992f414bafdcbaa14f4d39f2313bd8aa6eb4f8e9038488f7dc0'),
    'bit_certificate': ('bit_certificateStmt', 'BitVerifier', 'BitVerifier.bit_certificate', 'a76ebb1c740f5a87fbc4ad94df483cfe4e7b8e3b9b9af49e6c9b12695f67e375'),
    'shared_encoding': ('shared_encodingStmt', 'BitVerifier', 'BitVerifier.shared_encoding', 'd16b7a7404b733cbd668b05eea4077009800dce425e2b8ae593470704cabe977'),
    'in_np': ('in_npStmt', 'BitVerifier', 'BitVerifier.in_np', '9b93ace6e3369de6bad670a4dbd45d0965e7800d8579ba03c52e44a3a849e855'),
    'writer_work': ('writer_workStmt', 'BitReduction', 'BitReduction.writer_work', '4af4b2ca8aa75c34d2f4793cb3228f53f46df3f292c8cce4f7b2a8ebc5d0fd5b'),
    'degree_four_karp': ('degree_four_karpStmt', 'BitReduction', 'BitReduction.degree_four_karp', 'f1debb692a42b67f4f43ab335e1e1ab39aea29cdc592ee7fba9b42eb2f0e5e93'),
    'addressed_bit': ('addressed_bitStmt', 'WordMasks', 'WordMasks.addressed_bit', 'b0d3f30782f42a40b920de4bbd31462a3237937d71afa2aac929048c00d24ab3'),
    'mask_closure': ('mask_closureStmt', 'WordClosure', 'WordMasks.mask_closure', '318877694f09cd6050eb93a979b5d05551cdcaf694d49e1e3d5a911e0c4d828c'),
    'mask_greedy': ('mask_greedyStmt', 'WordGreedy', 'WordMasks.mask_greedy', '4bf361a45b428878c9b7900666ce11bd74efada1d4ca16bed49827649f0c4158'),
    'table_sat': ('table_satStmt', 'WordSAT', 'WordSAT.table_sat', '26eef80ec16cefc4bb3d85adf5f5f9e9cf522c420a50a4785add4ea0110c4668'),
    'word_clauses': ('word_clausesStmt', 'WordBudget', 'WordBudget.word_clauses', 'a86245ef08c60cb88b3062fc530983f298d49fde99eedbd646ede4199b4fed16'),
    'word_small': ('word_smallStmt', 'WordBudget', 'WordBudget.word_small', 'e6a2c64d898efb94c0e2247e291939cf399307c00b4d5d65f229e42fe179a56d'),
    'sparse_components': ('sparse_componentsStmt', 'Adjacency', 'SparseGraph.sparse_components', '8d5aa137f1c46f476e5c7e911ae8ac6ea0baae95ee90a17fc305a4d751101ca9'),
    'hierarchy_update': ('hierarchy_updateStmt', 'HierarchyInsert', 'Hierarchy.hierarchy_update', 'ba805a4a2134deacc3107298f5ea00e089f9e81eba652a0bbe210b92cd7e4ac4'),
    'hierarchy_schedule': ('hierarchy_scheduleStmt', 'HierarchySchedule', 'Hierarchy.hierarchy_schedule', 'c2876ef0be99cfa110a900fad8e49e3a3667e6f065260596da0f79b77bd644a5'),
    'endpoint_encoding': ('endpoint_encodingStmt', 'EndpointPrefix', 'EndpointBank.endpoint_encoding', '03e7c4f66e4c80fe89137494f83feec3450c3eca3eeca5bab0365cfd63260cb6'),
    'endpoint_prefix': ('endpoint_prefixStmt', 'EndpointPrefix', 'EndpointBank.endpoint_prefix', 'eb9ee7b819765cf63be98bd071abba22cb27ab4f3ff71ca0095d71898480b1d1'),
    'deterministic_small': ('deterministic_smallStmt', 'EncodedTime', 'EncodedTime.deterministic_small', 'f8a468590823d8cce338497ded3ddb6dd99580590b476286f277232a42812036'),
    'encoded_colouring': ('encoded_colouringStmt', 'EncodedTime', 'EncodedTime.encoded_colouring', 'cda5e89f22ed5e22748d265c3c4386e90324c07bb52f0ecdf43bc8738ef5c6ec'),
    'counted_reduction': ('counted_reductionStmt', 'AddressLists', 'AddressLists.counted_reduction', '1bc6e14b708b20da33b2b83c03a8f74f4f4a1b9b42293b94bf12e17fe2e658b8'),
    'queue_trial': ('queue_trialStmt', 'QueuePlan', 'QueueScan.queue_trial', '6134059b815756fec9e8d9de64b92a695aeb34fcabc5477a6bfa28952c6d3739'),
    'queue_resources': ('queue_resourcesStmt', 'QueuePlan', 'QueueScan.queue_resources', '635fa987fed43ec702a6280d2919d25a99199d6d6c037e93fd93f0923baf2fdb'),
    'flat_policy_counts': ('flat_policy_countsStmt', 'FlatRetries', 'Search.flat_policy_counts', '938fb2c3a8bffbcb5cb529134607208cf962abce544c5b47b2798c45efa087dc'),
    'discovery_order': ('discovery_orderStmt', 'DiscoveryPrefix', 'Discovery.discovery_order', 'c8adcd55805abec070b8896d6d08097b8998c3fb598f87c3ccc41646d23a82b8'),
    'discovery_prefix': ('discovery_prefixStmt', 'DiscoveryPrefix', 'Discovery.discovery_prefix', '7d4a1a4d27070a03614d18d4ff4c177e4874e78524cffa7aa06709d2c6a706e6'),
    'rank_projection': ('rank_projectionStmt', 'RankTable', 'RankTable.rank_projection', '574ecaefff240d6503862c77d9dfbf3fb4eeaef4cecd894cecb6e7ec1bc21dd5'),
    'child_labels': ('child_labelsStmt', 'ChildRanks', 'ChildRanks.child_labels', '2fc9ec43558cb6a63059c9a128c235f169136a46dc818482b6ceae4f3b6aaf41'),
    'child_search': ('child_searchStmt', 'ChildSearch', 'ChildRanks.child_search', 'a8aba45b353de0b70793408288579b9c2b7b5f8e0d26643debaf082a7ce52e40'),
    'interval_crossings': ('interval_crossingsStmt', 'IntervalCrossing', 'IntervalCrossing.interval_crossings', '632253de0f8fa3fa43934b1d138bb93b00cd3dc225975b4e3b4e423e93df8b6e'),
    'forest_owners': ('forest_ownersStmt', 'ForestOwners', 'ForestOwners.forest_owners', '16dd0128ed41a98e4f12b2710116081ed6256fc19fc164632d532321120e772e'),
    'forest_search': ('forest_searchStmt', 'ForestSearch', 'ForestOwners.forest_search', '486e57fcea555fd5aadfbf365eccb45b5522fbebf6d73e7653a9a0d4991ddc60'),
    'install_search': ('install_searchStmt', 'ForestSearch', 'ForestOwners.install_search', 'a487a2a69a030496e123c38ea8f514f62a222eebba9a9acff340e5c0c876ff75'),
    'profile_count': ('profile_countStmt', 'RowClasses', 'Run.profile_count', 'abd2dca2c0459b3f4f309796359db04ee7ce192653e5ba1b83fd3e363d05918f'),
    'redirect_spec': ('redirect_specStmt', 'Containers', 'Run.redirect_spec', 'f686a7dd53867a99a7bd39614cf0302aa0fad3fefc93e1b352bbc2953d70f125'),
    'proposals': ('proposalsStmt', 'Refine', 'Run.proposals', 'e20cec4d20c39cc03ab021c289e7b1ecbf2b02ca8e7fe24af6cfff319ee3d681'),
    'input_labels': ('input_labelsStmt', 'RunLabels', 'Run.input_labels', '196494e796eb037673e928b66f92e95717d68b1f2f6078e364e1630425714849'),
    'record_flags': ('record_flagsStmt', 'LiveRecords', 'Run.record_flags', 'b404438eac322fb888aff3e5e04919a0422e3425582138dd22abca803a4df287'),
    'complement_lookup': ('complement_lookupStmt', 'LiveRecords', 'Run.complement_lookup', 'f23d6ae6daf74f0ab9609413e47f894252d9eca39ccaad2de47855ea54ed6120'),
    'forest_insert': ('forest_insertStmt', 'RunMemory', 'Run.forest_insert', '6725baa7cc4287be67c897afaa8024d53682587f718397f1b607597598cbe033'),
    'bank_capacity': ('bank_capacityStmt', 'RunMemory', 'Run.bank_capacity', 'e74e5606ce917dbdb5fed65e2c61cabd88eaf0ff9510eb667c54520a638bb9f7'),
    'live_directory': ('live_directoryStmt', 'RecordBank', 'Run.live_directory', '817bfcd18fe1609c7e58eb97e1b85135f78c8ff25c105a99b76ae24a22264d39'),
    'interval_cut': ('interval_cutStmt', 'RunPrefix', 'Run.interval_cut', '7e255633905f6e40d9b2b581623f369c6c8991df9b9dff120912f9f9398664d3'),
    'sparse_preparation': ('sparse_preparationStmt', 'FastPrep', 'Run.sparse_preparation', '754742da9e7091b2eb21b1cf979ef620a11dd8351ffd0b480ab8277e9f2d6cd0'),
    'dense_cut': ('dense_cutStmt', 'DenseCosts', 'Run.dense_cut', '1060dc51632ea7cb7226c02fb22c1d0083471b561e0a986eac00bdfb2ab90af0'),
    'dense_preparation': ('dense_preparationStmt', 'DenseCosts', 'Run.dense_preparation', '77abc69792d0dc541bb29e006ee2e9c4e11dc173642fab3f7a36736f15ffe6ec'),
    'online_race': ('online_raceStmt', 'Online', 'Run.online_race', '4689a678918f729d187767a84fa293710e40833a59cc66f6bb33eda0c3990bea'),
    'whole_loop': ('whole_loopStmt', 'RunLoop', 'Run.whole_loop', '648a692047a9eccb5482e25c4c9ee1297b03355d1c90e7a928b852fb58cfc692'),
    'emission': ('emissionStmt', 'EmitRun', 'Run.emission', '1e09fd8a5c34969e5fb3e5688a996402b813032db6dd4159c0ebb00657b98a58'),
    'whole_dense': ('whole_denseStmt', 'WholeRun', 'Run.whole_dense', 'a2f672e48cd55eeeb21d323088469498aa268f13bf8239743bac413a9e5ad031'),
    'whole_interval': ('whole_intervalStmt', 'WholeRun', 'Run.whole_interval', 'e40d0c794e1304b035bb45ca9b5e384f6796fd261dd040081c32575299eba75f'),
    'checked_order': ('checked_orderStmt', 'OrderRun', 'Run.checked_order', '7a1091b95bfd92fc4564917763b690a791f1f9be0a7c22aa55442bffadf69f40'),
    'one_call_run': ('one_call_runStmt', 'OrderRun', 'Run.one_call_run', 'c64cbf0feed2341c81e62ebd20a5dd60e006d474d2e41e47d5e6b78c99b5e05f'),
    'expanded_active': ('expanded_activeStmt', 'FullCounts', 'Expanded.expanded_active', '711dc9ad6bd7ec8d795af505f9233035bdbf23c6c752ebfc50df3fba49ef0843'),
    'expanded_ordinary': ('expanded_ordinaryStmt', 'FullCounts', 'Expanded.expanded_ordinary', '662cccb0c818d36e711a260c460fcf76b1314553ce323f2e8648299cf28b80da'),
    'full_inputs': ('full_inputsStmt', 'FullInput', 'Expanded.full_inputs', 'cb2da85ff5ea5d4f1850828638081b70df9f1eba62424832a51e3fdd8dd5aadd'),
    'graph_karp': ('graph_karpStmt', 'Karp', 'Karp.graph_karp', 'f14f8e49ea8cf39c0d3e003c7b6758dde801769e8fcb90cfa0e8907884e0c618'),
}

PROOF_TYPES = '72f377540d9538c665c9b47c639f2b723d071a9f835a667c1fa04b6e63ac9636'

# Order matters. The same order is required in the closed conjunction.
EXPORT_TARGETS = tuple(dict.fromkeys((*LEGACY_TARGETS, *(
    "PersistentPhylogeny." + target for k, (_, _, proof, _) in HEADLINES.items()
    for target in (proof, "SpecGate." + k + "_rfl", "Audit." + k + "_rfl", "Audit." + k)
), "PersistentPhylogeny.Audit.verified_bundle")))

FORBIDDEN_PATTERN = re.compile(
    r"\b(?:sorry|admit|native_decide|sorryAx|unsafe|axiom|axioms|constant|constants|opaque|"
    r"implemented_by|extern|run_tac|run_cmd|run_elab|elab_rules|syntax|macro_rules|macro)\b"
    r"|\bset_option\s+linter\b|\bofReduceBool\b|\bofReduceNat\b"
)
OPEN_WORK = [
    "Validate the block costs and workspace reservations against the word-array implementation",
    "Identify the checked expanded-mask call semantics with the original bit evaluator at every depth",
    "Refine remaining live-record primitives to the interval array model, including complement lookup",
]

# Protect the meanings of cost counters, branching policies and interpreters as
# well as the statement texts. These are regression pins, not proof validation.
MODEL_DEFINITIONS = {
    'ForestSearch': '3c2443d18a0f9cd2e2554b3dcc7034dd4144d7b87149e7e59784f6ddb82fb2aa',
    'ForestOwners': 'a26df0c8097634c77a22ec8e65c72aa4fdda66421ce62d49a0313de0740f83f4',
    'IntervalCrossing': 'df0ff3910b0243f91f9166bc93835bb59d8d3f9ec199675733943c81b7c477dd',
    'ChildSearch': '82d20bed4e2ba396ae2519b53327dc82350d9cda5387a3ceecabe1112fbd13e7',
    'ChildRanks': 'b104269510d4c640c1eb576d4a29b25312f7587827475beeef00d94e9eb424d8',
    'RankTable': '4db4321fe4ac5c2767b1c1013021a002326168ee1babb51171d2835b5823bdf5',
    'DiscoveryPrefix': 'dc164fb3be6f9e9b79e998989ae551d64910a9aa73b095a561ada7a78aa6f248',
    'Discovery': 'b4822dee9b68856f0c6e6764d7b6f11d522e951f02312b497f4afb253d9b9c6b',
    'DirectOffers': '7efb223d8f8d0847124dfaff94c7361eef1a9062757eb5332d8a0b633b531648',
    'Direct': '5e4af7fbb6d7255c431e51b59c7539b5363016b1c180639c419a930c395e6183',
    'Queries': '3dcfaefa338b3a4b41ad337968d0dd2150fdc5c79d39486f4e075361e7916478',
    'Uniform': 'e8be795515164987746bf71d09da1feab876fa56478223c2bddd0fd6dda5e083',
    'FlatRetries': '2929b2a0c4c876144f5e1f8073329d3fab94b8b98218c38a7983e781414d632c',
    'Search': '0847849c1699fc979ba0536b0d81194bd790086a5bfb5a9c504ecf7667c8f3af',
    'NegativeLayers': '7d22faffb48cac48b28c5a51f432b3eab27fe46275db2b132dddee9455d72675',
    'PackedSearch': '60fa4ac099492992a909155cadc5a1def2539ebd958f6306ee6c956affde5ec4',
    'BitVerifier': '64bdd7925e19f2d4565644603973dd368b962368a7e37a4e446129c3c1b3bcab',
    'BitReduction': 'd7e02875508f17ac5170718400ea6b4fc63b995ab39ccb5ec71951b72a78bfd3',
    'WordMasks': 'd7a1cf6c5de6d5837a5807fbddb6bd69a95aa0e001a7f207edaa5b4567aa7395',
    'WordClosure': '5a583fceb096e4cf6b9659a8a69cdd8b80113e0c34aef11d9e6717e5cf9553e9',
    'WordGreedy': '5cbabdee581746e0726a065f39a64dc077910b88be2d7d8c4c65e0fa4308caf6',
    'WordSAT': '215bc5b3bb919688f10f5fe71a6753dc8de71fce667bb93ef64c6cd066069796',
    'WordBudget': '9d78bdda3db8e33a19994b441d58f1170a4041dd7748ce2cb5d2894bbe543042',
    'EncodedTime': '80bc221e85fbe6c2e0548912efd80f807d49acfbfb5f95273102edaf3966f2e6',
    'AddressLists': '138cc80d9ac264627626e525ff34faec688c23eab764e39158efc685c3196d19',
    'SparseGraph': 'eec89b0877be00d7e2c9148e73ac542a83693a95a58438460de816490675ef40',
    'Adjacency': '64b00cd9e861629b7ee29a53939e90430023d2d2dcb190797d094ff4074baaf9',
    'Hierarchy': 'cf0e0be640294d54b9f0921b865f11333c30de8903d23ac1138e161763b8e9ae',
    'HierarchyInsert': 'e1b60950118d5f3496591b27b7cbe4927034d512abe57701ce8447328778ec6c',
    'HierarchySchedule': '4bcd0cfa7b4ca767fd672ab311224134fb9c6487818f77373d0ccb6f763efdbd',
    'EndpointBank': '30f552272e480abfdb5ea7178c0977b0d1689b4890dabeae1f3dd0c0e2a4d528',
    'EndpointSweep': 'f1b844bbf0193520c4ad86fdc2a09743493e4b20ac22788a8d20679e0ea1f11a',
    'EndpointPrefix': '5869ab2b2a9df369ea2175eef33bf8fc5a9ce4712563675d0c1bcf86b4455ada',
    'QueueScan': 'c649edfae59d11d243a5d7b3d0b35e1f7644fa44d2dfd553a34835469d71872c',
    'QueueStep': 'dedc1eec198a362b974bffeb37eb8e69691b520c5c7a165e12209fe6b965dba2',
    'QueueLoop': 'f523d65d004966ef989e869a11ac8e2a1525fae632b09ad9995dbf560384d32c',
    'QueuePlan': '31490d0fa3a27e64484de16f1fdd22abc94b583adc1986de436e4ee339f1eb2b',
    'RunState': '64f96099d0bc31cb3c50131b127fa38c4d91c5ef985968f951968aa5168faacc',
    'RowClasses': '10560f91bab5a39a11d509ca1072e49a0731830da7d914a2041e30326e7c7471',
    'RunQueue': 'ece908764ca2f3c19b4f33b827cd95ac4c3e9f01de660f61ad5c75ef1ce9aa7b',
    'Containers': 'fa0b382fa49fd322db7711abccf002cfbe0a747e8e937b04e592c1a3d9a456a9',
    'Growth': '452b9027fa439ad0f04499e5ed68f657e662cc72c9c1138abdc1ded5c5af21e3',
    'Refine': '28ddf917d976b9aa451a7d7cfd2946d6761d24ebd335ac900e30f589d04c29e5',
    'RunLabels': 'd78dc73c7b9d413de7e53a03e572a2dea9b650c106a9df07e296daa730bcff22',
    'LiveRecords': 'f4023af0ed39043421208f0afa4c912a203b1f85683e6dd1a173718bb126ebfb',
    'RunMemory': '01110530931faaeb4a632cb4e45b3a55acba8782624d349e4b5d33812f9f67ef',
    'RecordBank': 'a7aa8d91d1c1cc7e46a1dc6ae941c5eb3beda5bb755d6aab1833aed687efafbf',
    'RunOrder': '7f5c1f4eac38496f96f14e0592447174004bb2748956ff754e2cb0df47de3f1c',
    'RunPrefix': 'f56067c572106f52995d76a71bae28a3016a7c584ed24c423dfad5e2c5324fd6',
    'FastPrep': '06905bec1c22c56ce3592aa07b67698a7c155b4d6d910ec465425409d2c5e4b5',
    'DenseCosts': 'c5b0f46a459f847e68932353e5bce6f77b0c0c75b112cfef9c429445f6c60805',
    'ClockRace': '795e141b366d3884785222ba2679a336fb1d8eb1fc6e76b5f65edb01877f00bd',
    'Online': '79d5ee71dd787754f48922992ac70de1f0ecfb6d454c4dd21d1cbae22cc15645',
    'RunPass': 'b1e4a8d3cc5098ff16749024ca128fcd9b9af5ceb589d8dafe6306dd8c3a811b',
    'RunLoop': '83a0b1341b495ce78c921a3563491fc5202dd5865fbd93dbef85de3871a0d23a',
    'EmitRun': '7576141aa06e5c194c448abdc94ec7c73829e38f057e7409b7f928a57de3928b',
    'WholeRun': '285230190601cc6f88420cb05d9d3db5f8af7c38acc7d159b223c527ef6cbb0b',
    'OrderRun': 'b0d3248824e5e95c60d3e91f5fa580a0fae8c2d1fa88a4ec3c8f557612817475',
    'Expanded': '11f2092472865ba388781233d5105fad969c9d314585fe60a61b003d9a4252ce',
    'FullGains': 'd93939e20cdb98a560908ce023e92e3fb865ce99d56eff1a87b029d272b3faa9',
    'FullLists': '7c8bdfc510012fd41bfbb96a02e2a77fee9dc7ae948b436586909a0831a88622',
    'FullCounts': 'e0446925e2e013c398aaa050629cc342d2f2e06817519f65ee3e8eaec50e0e3e',
    'FullInput': '6726ace28f57dd915862d10f7ede08389a3343f3a36fd2504780e3b55deb3f7f',
    'Karp': '9c38c9ed29d6d2e270f16284558e4a9e09ae5a129e9ea6943478e5212205fb4a',
}


def lean_code(raw: str, name: str) -> str:
    """Blank strings, line comments and nested block comments, preserving line numbers."""
    out = list(raw)
    depth = i = 0
    string = line = False
    while i < len(raw):
        c = raw[i]
        if c == "\n":
            line = False
            i += 1
            continue
        n = 1
        if line:
            pass
        elif string:
            if c == "\\":
                n = 2
            elif c == '"':
                string = False
        elif raw.startswith("/-", i):
            depth += 1
            n = 2
        elif depth:
            if raw.startswith("-/", i):
                depth -= 1
                n = 2
        elif raw.startswith("--", i):
            line = True
        elif c == '"':
            string = True
        else:
            i += 1
            continue
        for j in range(i, min(i + n, len(out))):
            if out[j] != "\n":
                out[j] = " "
        i += n
    if depth or string:
        raise RuntimeError(f"{name}: unterminated string or comment")
    return "".join(out)


def normalized(s: str) -> str:
    return " ".join(s.split())


def declarations(src: str, kind: str) -> dict[str, str]:
    result = {}
    for m in re.finditer(r"^" + kind + r"\s+([\w.']+)\b([\s\S]*?)(?=^\S|\Z)", src, re.M):
        name = m[1]
        if name in result:
            raise RuntimeError(f"Duplicate {kind} {name}")
        result[name] = normalized(m[2])
    return result


def verify_gates(modules: dict[str, str]) -> None:
    sg = modules["PersistentPhylogeny.SpecGate"]
    au = modules[MAIN_MODULE]
    specs = declarations(sg, "def")
    gates = declarations(sg, "theorem")
    proofs = declarations(au, "theorem")
    def demand(ok: bool, message: str) -> None:
        if not ok:
            raise RuntimeError(message)
    for mod, src in modules.items():
        if mod in (MAIN_MODULE, "PersistentPhylogeny.SpecGate", "PersistentPhylogeny"):
            continue
        if mod.replace(".", "/") + ".lean" in PINNED:
            continue
        module_name = mod.rsplit(".", 1)[-1]
        expected = {k for k, row in HEADLINES.items() if row[1] == module_name}
        actual = set(re.findall(r"^[ \t]*(?:@\[[^\n]*?\][ \t]*)?(?:(?:public|protected)[ \t]+)?theorem[ \t]+([\w.']+)", src, re.M))
        demand(actual <= expected, f"{mod}: unregistered public theorems {sorted(actual - expected)}")
    for file, digest in MODEL_DEFINITIONS.items():
        mod = "PersistentPhylogeny." + file
        demand(mod in modules, f"Missing algorithm or encoding {mod}")
        definitions = re.finditer(
            r"^(?:noncomputable\s+)?(?:def|abbrev|inductive|structure)\s+[\s\S]*?(?=^\S|\Z)",
            modules[mod], re.M,
        )
        source = "\n".join(normalized(m[0]) for m in definitions)
        demand(bool(source) and hashlib.sha256(source.encode()).hexdigest() == digest,
               f"Changed model definitions in {mod}")
    implemented = []
    for key, (spec, file, proof, sha) in HEADLINES.items():
        body = specs.get(spec, "")
        prefix = ": Prop := "
        demand(body.startswith(prefix), f"Missing or parameterized SpecGate.{spec}")
        stmt = body[len(prefix):]
        demand(hashlib.sha256(stmt.encode()).hexdigest() == sha, f"Changed specification {spec}")
        for table, mod, qualifier in ((gates, "SpecGate", ""), (proofs, "Audit", "SpecGate.")):
            expected = f": {qualifier}{spec} = ({stmt}) := rfl"
            demand(table.get(key + "_rfl") == expected, f"Missing or altered gate {mod}.{key}_rfl")
        allowed_proofs = {f": SpecGate.{spec} := @{proof}"}
        if "." not in proof:
            allowed_proofs.add(f": SpecGate.{spec} := @PersistentPhylogeny.{proof}")
        demand(proofs.get(key) in allowed_proofs, f"Missing or altered proof Audit.{key}")
        src = modules["PersistentPhylogeny." + file]
        matches = re.findall(r"^(?:theorem|lemma)\s+" + re.escape(key) + r"\b([\s\S]*?)(?=^\S|\Z)", src, re.M)
        demand(len(matches) == 1, f"Missing or ambiguous source proof {proof}")
        head = re.split(r" :=(?= by|\n| rfl)", matches[0], maxsplit=1)
        demand(len(head) == 2 and normalized(head[1]) not in ("", "by"), f"No proof body in {proof}")
        implemented.append(proof + " " + normalized(head[0]))
    demand(hashlib.sha256("\n".join(implemented).encode()).hexdigest() == PROOF_TYPES,
           "A registered implementation theorem changed its signature")
    typ = " ∧ ".join("SpecGate." + row[0] for row in HEADLINES.values())
    val = ", ".join(HEADLINES)
    demand(proofs.get("verified_bundle") == f": {typ} := ⟨{val}⟩", "Incomplete or parameterized verified_bundle")
    demand(set(specs) == {v[0] for v in HEADLINES.values()}, "Unregistered specification")
    demand(set(gates) == {k + "_rfl" for k in HEADLINES}, "Unregistered specification gate")
    demand(set(proofs) == set(gates) | set(HEADLINES) | {"verified_bundle"}, "Unregistered audit proof")
    printed = re.findall(r"^#print[ \t]+axioms[ \t]+(\S+)[ \t]*$", au, re.M)
    demand(tuple(printed) == EXPORT_TARGETS, "Incomplete or reordered #print axioms inventory")
    for name in (MAIN_MODULE, "PersistentPhylogeny.SpecGate"):
        demand(re.findall(r"^namespace\s+(\S+)", modules[name], re.M) ==
               ([name] if name == MAIN_MODULE else [name, name]), f"Altered namespace in {name}")
        if re.search(r"^(?:variable|include|omit|axiom|universe|local|instance)\b", modules[name], re.M):
            raise RuntimeError(f"Unexpected ambient parameters or instances in {name}")


def scan_sources(root: Path, strict: bool) -> dict:
    files = [root / "PersistentPhylogeny.lean", *sorted((root / "PersistentPhylogeny").rglob("*.lean"))]
    modules = {}
    total_lines = 0
    hashes = {}
    for rel, sha in PINNED.items():
        if hashlib.sha256((root / rel).read_bytes()).hexdigest() != sha:
            raise RuntimeError(f"Changed pin or preserved core file {rel}")
    for path in files:
        name = ".".join(path.relative_to(root).with_suffix("").parts)
        raw = path.read_text(encoding="utf-8")
        hashes[name] = hashlib.sha256(path.read_bytes()).hexdigest()
        total_lines += len(raw.splitlines())
        code = lean_code(raw, name)
        if re.search(r"(?<=[\]\)])\\n[ \t]{2,}(?=\w)", code):
            raise RuntimeError(f"{name}: literal newline escape in command")
        for m in FORBIDDEN_PATTERN.finditer(code):
            if m[0] == "axioms" and code[:m.start()].endswith("#print "):
                continue
            line = code.count("\n", 0, m.start()) + 1
            raise RuntimeError(f"{name}:{line}: forbidden construct {m[0]!r}")
        if not code.lstrip().startswith("module\n"):
            raise RuntimeError(f"Missing module header in {name}")
        if strict and name != "PersistentPhylogeny" and "@[expose] public section" not in code:
            raise RuntimeError(f"Missing exposed public section in {name}")
        stack = []
        for pos, token in enumerate(code):
            if token in "({[⟨":
                stack.append((token, pos))
            elif token in ")}]⟩":
                if not stack or stack.pop()[0] != "({[⟨"[")}]⟩".index(token)]:
                    raise RuntimeError(f"{name}:{code.count(chr(10), 0, pos)+1}: unmatched {token}")
        if stack:
            raise RuntimeError(f"{name}: unclosed delimiter at offset {stack[-1][1]}")
        if strict:
            scopes = []
            for line in code.splitlines():
                stripped = line.strip()
                match = re.fullmatch(r"(namespace|section)(?:\s+([\w.]+))?", stripped)
                if match:
                    scopes.append(match[2])
                elif re.fullmatch(r"end(?:\s+[\w.]+)?", stripped):
                    closing = stripped[3:].strip()
                    if not scopes or (closing and scopes[-1] != closing):
                        raise RuntimeError(f"{name}: mismatched end {closing}")
                    scopes.pop()
            if scopes:
                raise RuntimeError(f"{name}: unclosed section or namespace {scopes}")
        modules[name] = code
    seen, visiting = set(), set()
    def walk(mod: str) -> None:
        if mod in visiting:
            raise RuntimeError(f"Import cycle at {mod}")
        if mod in seen:
            return
        if mod not in modules:
            raise RuntimeError(f"Unresolved local module {mod}")
        visiting.add(mod)
        for m in re.finditer(r"^(public\s+)?import[ \t]+([\w.]+)", modules[mod], re.M):
            if not m[1] and strict:
                raise RuntimeError(f"Non-public import in {mod}")
            if m[2].startswith("PersistentPhylogeny"):
                walk(m[2])
            elif not m[2].startswith("Mathlib."):
                raise RuntimeError(f"Unexpected dependency {m[2]}")
        visiting.remove(mod)
        seen.add(mod)
    walk("PersistentPhylogeny")
    if strict:
        if seen != set(modules):
            raise RuntimeError(f"Unreachable modules: {sorted(set(modules)-seen)}")
        verify_gates(modules)
    return dict(files=len(files), lines=total_lines, sha256=hashes, forbidden_hits=0,
                reached=len(seen), checked_specs=len(HEADLINES) if strict else 0,
                checked_models=len(MODEL_DEFINITIONS) if strict else 0,
                checked_targets=len(EXPORT_TARGETS) if strict else 0)



AXIOM_LINE_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]", re.DOTALL)
NO_AXIOM_LINE_RE = re.compile(r"'([^']+)' does not depend on any axioms")


def build_base_env() -> dict[str, str]:
    env = dict(os.environ)
    elan_home = Path(env.get("ELAN_HOME") or (Path.home() / ".elan"))
    elan_bin = elan_home / "bin"
    if elan_bin.is_dir():
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def resolve_lake_binaries(root: Path, env: dict[str, str]) -> dict[str, Path]:
    names = ("lake", "lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")
    bins: dict[str, Path] = {}
    lake_path = shutil.which("lake", path=env.get("PATH", ""))
    if lake_path is None:
        raise FileNotFoundError("Could not locate `lake` on PATH or under ELAN_HOME/bin")
    bins["lake"] = Path(lake_path)
    probe = " ; ".join(f"command -v {name} || true" for name in names[1:])
    proc = subprocess.run(
        [str(bins["lake"]), "env", "sh", "-c", probe],
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=True,
    )
    resolved = [Path(line.strip()) for line in proc.stdout.splitlines() if line.strip()]
    by_name = {p.name: p for p in resolved}
    for name in names[1:]:
        if name in by_name:
            bins[name] = by_name[name]
    return bins


def run_checked(cmd: list[str], root: Path, env: dict[str, str], label: str) -> str:
    proc = subprocess.run(
        cmd,
        cwd=root,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        tail = proc.stdout[-4000:] if proc.stdout else "(no output)"
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}:\n{tail}")
    return proc.stdout


def check_print_axioms(root: Path, env: dict[str, str], lake_bin: Path) -> tuple[dict[str, list[str]], str]:
    snippet_lines = ["import PersistentPhylogeny"] + [f"#print axioms {t}" for t in EXPORT_TARGETS]
    proc = subprocess.run(
        [str(lake_bin), "env", "lean", "--stdin"],
        cwd=root,
        env=env,
        input="\n".join(snippet_lines) + "\n",
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"`#print axioms` failed:\n{proc.stdout}")
    reported: dict[str, list[str]] = {}
    for m in AXIOM_LINE_RE.finditer(proc.stdout):
        name, raw_ax = m.group(1), m.group(2).strip()
        reported[name] = [part.strip() for part in raw_ax.split(",") if part.strip()]
    for m0 in NO_AXIOM_LINE_RE.finditer(proc.stdout):
        reported[m0.group(1)] = []
    missing = [t for t in EXPORT_TARGETS if t not in reported]
    if missing:
        raise RuntimeError(f"Missing `#print axioms` output for: {missing}\n{proc.stdout}")
    for name, axioms in reported.items():
        extra = set(axioms) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unpermitted axioms for {name}: {sorted(extra)}")
    return reported, proc.stdout


def audit_ndjson_export(export_path: Path, expected_thms: tuple[str, ...]) -> dict[str, object]:
    names: dict[int, str] = {0: ""}
    axioms: set[str] = set()
    found_thms: set[str] = set()
    decl_counts: dict[str, int] = {}
    digest = hashlib.sha256()

    with export_path.open("rb") as stream:
        header = stream.readline()
        if not header:
            raise RuntimeError("Empty leanexport output")
        digest.update(header)
        meta = json.loads(header)["meta"]
        line_count = 1
        for raw_line in stream:
            line_count += 1
            digest.update(raw_line)
            if raw_line.startswith(b'{"in":'):
                record = json.loads(raw_line)
                part = record.get("str") or record["num"]
                atom = part["str"] if "str" in part else str(part["i"] if "i" in part else part.get("num"))
                prefix = names[part["pre"]]
                names[record["in"]] = f"{prefix}.{atom}" if prefix else atom
                continue
            record = json.loads(raw_line)
            if "axiom" in record:
                ax_name = names[record["axiom"]["name"]]
                if ax_name not in ALLOWED_AXIOMS:
                    raise RuntimeError(f"Unpermitted axiom in NDJSON export: {ax_name}")
                axioms.add(ax_name)
                decl_counts["axiom"] = decl_counts.get("axiom", 0) + 1
            elif "thm" in record:
                thm = record["thm"]
                thm_name = names[thm["name"]]
                if thm_name in expected_thms:
                    if "type" not in thm or "value" not in thm:
                        raise RuntimeError(f"Exported theorem {thm_name} missing type or proof term")
                    found_thms.add(thm_name)
                decl_counts["thm"] = decl_counts.get("thm", 0) + 1
            else:
                for key in ("def", "opaque", "inductive", "ctor", "rec", "quot"):
                    if key in record:
                        decl_counts[key] = decl_counts.get(key, 0) + 1
                        break

    missing = set(expected_thms) - found_thms
    if missing:
        raise RuntimeError(f"Missing target theorems in NDJSON export: {sorted(missing)}")

    return {
        "lean_githash": meta["lean"]["githash"],
        "lean_version": meta["lean"].get("version"),
        "bytes": export_path.stat().st_size,
        "lines": line_count,
        "sha256": digest.hexdigest(),
        "axioms": sorted(axioms),
        "targets": sorted(found_thms),
        "decl_counts": decl_counts,
        "total_exported_decls": sum(decl_counts.values()),
    }


def main() -> int:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true",
                        help="Run source checks only. Never look up or execute a toolchain.")
    parser.add_argument("--require-complete", action="store_true",
                        help="Require the entire registered target inventory, both gates, exact bundle and import closure.")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--report", type=Path, help="Summary as plain text.")
    parser.add_argument("--json-out", type=Path)
    parser.add_argument("--nanoda-out", type=Path, help="Store the actual Rust checker transcript on replay.")
    parser.add_argument("--axioms-out", type=Path, help="Store actual #print axioms output on replay.")
    parser.add_argument("--archive", type=Path, help="Retain the verified NDJSON as gzip on replay.")
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("--threads must be positive")
    root = Path(__file__).resolve().parent
    start = time.monotonic()
    messages = []
    def emit(msg):
        print(msg, flush=True)
        messages.append(msg)
    def save(path, content):
        if path is not None:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content, encoding="utf-8")
    data = dict(mode="static" if args.static_only else "replay",
                require_complete=args.require_complete, paper_complete=False, outstanding=list(OPEN_WORK),
                targets=EXPORT_TARGETS, kernel_replay="not run", status="error")
    try:
        strict = args.require_complete or not args.static_only
        source = scan_sources(root, strict)
        data["source"] = source
        emit(f"Source audit OK. {source['files']} files, {source['lines']} lines, 0 forbidden constructs.")
        if strict:
            emit(f"All {len(HEADLINES)} registered statements, both rfl gates, closed bundle and {len(EXPORT_TARGETS)} targets present.")
        emit(f"Open proof obligations: {len(OPEN_WORK)}. See COVERAGE.md.")
        if strict:
            emit(f"Definition checks passed in {len(MODEL_DEFINITIONS)} algorithm and encoding modules.")
        if args.static_only:
            emit("Static checks passed. No compilation, axiom evaluation, export or kernel replay was performed.")
            if args.axioms_out or args.nanoda_out or args.archive:
                emit("Replay-only files were left untouched.")
            data["status"] = "static_pass"
            return 0
        env = build_base_env()
        env["LEAN_NUM_THREADS"] = str(args.threads)
        bins = resolve_lake_binaries(root, env)
        for required in ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin"):
            if required not in bins:
                raise FileNotFoundError(f"Required binary {required} not found in lake env")
        if not args.skip_build:
            run_checked([str(bins["lake"]), "--wfail", "build", "PersistentPhylogeny", MAIN_MODULE],
                        root, env, "lake --wfail build")
            emit("Warning-strict build passed.")
        else:
            emit("Build skipped by request.")
        data["build"] = "skipped" if args.skip_build else "passed"
        data["axioms"], transcript = check_print_axioms(root, env, bins["lake"])
        save(args.axioms_out, transcript)
        emit("All axiom reports checked.")
        with tempfile.TemporaryDirectory(prefix="persistent-phylogeny-verify-") as tmp:
            export = Path(tmp) / "audit.ndjson"
            with export.open("wb") as out:
                subprocess.run([str(bins["lake"]), "env", str(bins["leanexport"]), MAIN_MODULE, "--", *EXPORT_TARGETS],
                               cwd=root, env=env, stdout=out, check=True)
            data["export"] = audit_ndjson_export(export, EXPORT_TARGETS)
            emit(f"Checked proof terms and axiom whitelist in export {data['export']['sha256']}.")
            for name in ("leanchecker", "leanchecker-paranoid"):
                out = run_checked([str(bins[name]), "--from-export", str(export)], root, env, name)
                data[name] = out[-4000:]
                emit(f"{name} replay passed.")
            config = Path(tmp) / "nanoda.json"
            save(config, json.dumps(dict(export_file_path=str(export), permitted_axioms=sorted(ALLOWED_AXIOMS),
                unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                pp_to_stdout=True, print_success_message=True, num_threads=args.threads)))
            out = run_checked([str(bins["nanoda_bin"]), str(config)], root, env, "nanoda_bin")
            save(args.nanoda_out, out)
            data["nanoda_bin"] = out[-4000:]
            data["kernel_replay"] = "passed"
            emit("Rust replay passed.")
            if args.archive:
                args.archive.parent.mkdir(parents=True, exist_ok=True)
                with export.open("rb") as inp, args.archive.open("wb") as dest:
                    with gzip.GzipFile(fileobj=dest, mode="wb", filename="", mtime=0) as stream:
                        shutil.copyfileobj(inp, stream)
                digest = hashlib.sha256()
                with args.archive.open("rb") as src:
                    for chunk in iter(lambda: src.read(1 << 20), b""):
                        digest.update(chunk)
                data["archive_sha256"] = digest.hexdigest()
        data["status"] = "replay_pass"
        return 0
    except (RuntimeError, OSError, ValueError, KeyError, subprocess.SubprocessError) as err:
        data["error"] = str(err)
        emit(f"Audit failed. {err}")
        return 1
    finally:
        data["seconds"] = time.monotonic() - start
        save(args.json_out, json.dumps(data, indent=2, ensure_ascii=False) + "\n")
        save(args.report, "\n".join(messages) + "\n")


if __name__ == "__main__":
    raise SystemExit(main())
