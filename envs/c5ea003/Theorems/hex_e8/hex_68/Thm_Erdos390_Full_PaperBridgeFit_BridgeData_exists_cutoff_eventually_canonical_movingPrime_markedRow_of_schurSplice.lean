-- Prove2me | Theorems.hex_e8.hex_68.Thm_Erdos390_Full_PaperBridgeFit_BridgeData_exists_cutoff_eventually_canonical_movingPrime_markedRow_of_schurSplice
-- name    : Erdos390.Full.PaperBridgeFit.BridgeData.exists_cutoff_eventually_canonical_movingPrime_markedRow_of_schurSplice
-- status  : Proved
-- author  : @doctosil
-- created : 2026-09-17T16:59:41.893964+00:00
-- url     : https://prove2.me/theorems/e86879df-3cd1-43e0-8cae-06d4c37baa20
-- title:
--   Canonical moving-prime marked row from a Schur decomposition
-- statement:
--   Fix physical intervals between 1 and U≥1 and a guard ledger. There is a cutoff W₀ before all subsequent head and effective-ball choices. For W≥W₀, choose nonnegative CinvOrd,Tband,targetScale,Creg, positive γslow, a finite nonempty head family supported on primes ≤W, and a ball radius and positive target margin. There is Crow≥0 chosen before the relative mesh. For every mesh with δ>0, eventually any bridge whose sample equals the guarded canonical sample, whose physical intervals are separated and whose guarded cells remain nonempty, whose partition is the canonical mesh partition, and whose scale is w=δ+η has the following property. The barycentric target has the stated positive cell-mass margin and its baseline equals the bridge baseline. Suppose the full covariance has a positive gap on the ball; a family e_z equals the actual nuisance-Schur operator; its ordinary inverse norm is at most CinvOrd; the two-stage slow variance is at least γslow w²; the compensated target is at most w·targetScale; the projected band target norm is at most Tband; and the actual regression sharp norm is at most Creg w. For any finite set of monitored band primes, the covariance between marked valuation and the target vector-field score satisfies the displayed bound throughout the ball. The constant does not depend on the mesh.
--
--   $$\left|\operatorname{Cov}_{\xi(z)}\!\left(v_p,\operatorname{score}(\operatorname{vectorField}(\operatorname{targetVector}(\Delta),\xi(z)))\right)\right|\le C_{\rm row}/p.$$
-- source:
--   https://github.com/ShouqiaoW/erdos/blob/61325b10bbdc29f4fb5e0618b414b9f2189333ad/390/lean/Erdos390/Full/PaperProposition87CanonicalMarkedProfilesEventually.lean#L38-L562

import Definitions.hex_57.hex_31.Def_erdos390_remaining_analytic_propositions_001
import Definitions.hex_38.hex_ee.Def_erdos390_analytic_nonstep_certificate
import Mathlib
import Definitions.hex_76.hex_96.Def_erdos390_source_bank_interface
import Definitions.hex_5d.hex_4e.Def_erdos390_dickman_step_function
import Theorems.hex_39.hex_e2.Thm_MediumPNT
import Definitions.hex_75.hex_e8.Def_erdos390_analytic_foundations_001
import Theorems.hex_b9.hex_e5.Thm_Erdos390_Full_DickmanBasic_kernel_product_bound
import Theorems.hex_ea.hex_3f.Thm_Erdos390_Full_DickmanBasic_rho_pos_on_zero_five
import Theorems.hex_ee.hex_53.Thm_Erdos390_Full_DickmanBasic_kernel_secondDerivative_first_bound
import Definitions.hex_3e.hex_11.Def_erdos390_analytic_foundations_002
import Definitions.hex_8a.hex_dc.Def_erdos390_analytic_foundations_003
import Definitions.hex_9b.hex_d3.Def_erdos390_analytic_foundations_004
import Definitions.hex_85.hex_b7.Def_erdos390_analytic_foundations_005

universe u_1

theorem Erdos390.Full.PaperBridgeFit.BridgeData.exists_cutoff_eventually_canonical_movingPrime_markedRow_of_schurSplice : Erdos390.RemainingAnalyticGoal001_014.{u_1} := by sorry
