-- Prove2me | Theorems.hex_e3.hex_0f.Thm_Formalism_MainNotions_BridgeLemma_numerical_bound_second_case
-- name    : Formalism.MainNotions.BridgeLemma.numerical_bound_second_case
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:22:45.560076+00:00
-- url     : https://prove2.me/theorems/e30f74b5-8f71-5822-a04e-7034471a6c14
-- title:
--   Bridge Lemma: numerical bound second case
-- statement:
--   The Bridge Lemma construction uses the numerical bound second case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L1335-L1369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyStatementOfItemsFourSeven.lean#L1335-L1369

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_3e.hex_0d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_AbsPointwiseMonoConstant
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped InnerProductSpace

theorem Formalism.MainNotions.BridgeLemma.numerical_bound_second_case (k r : ℕ) (Ca C A G T T' g v t Dr sh ch la lc pa pc hs Jop dim : ℝ)
    (hr : 1 ≤ r) (hk : 2 * r + 6 ≤ k) (hCa : 0 < Ca) (hCaC : Ca ≤ C) (hCk : C ≤ k)
    (hA : 6 * Real.exp 1 * Real.pi * A ≤ C) (hG : 0 < G) (hT : 0 < T) (hT' : 0 < T') (hg : 1 ≤ g) (hv : 1 ≤ v)
    (ht : 0 < t) (hDr : 0 < Dr)
    (hlac : la ≤ lc) (hpa : 1 ≤ pa) (hpac : pa ≤ pc) (hhs : 0 ≤ hs) (hJop : 0 ≤ Jop) (hdim : 0 < dim)
    (hDl : Dr ^ (2 * r + 4) ≤ la) (hsh : 0 < sh) (hch : 0 ≤ ch) (hcs : ch ^ 2 = sh ^ 2 + 1)
    (hGs : G = T * T' * Dr ^ 2 * sh ^ 2) (hTA : T' / T ≤ A) (hlow : (k : ℝ) ^ (3 * r) ≤ g⁻¹ ^ (2 * r + 2) * T' * t)
    (hL2 : nv k r G T g v * hs / dim ≤ la * t⁻¹ ^ k)
    (hABS : Jop ≤ pa * (Ca / (k * v)) ^ (r * (k - 2 - r)) * Dr⁻¹ ^ (k - 2 - r)) (hrank : hs ≤ dim * Jop ^ 2) :
    nv k r G T g v * hs * ((1 + ch) / sh) ^ (2 * k) * T⁻¹ ^ k / dim ≤ lc * pc ^ 2 * (C / k) ^ k := by sorry
