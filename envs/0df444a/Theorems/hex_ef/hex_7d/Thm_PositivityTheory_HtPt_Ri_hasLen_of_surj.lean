-- Prove2me | Theorems.hex_ef.hex_7d.Thm_PositivityTheory_HtPt_Ri_hasLen_of_surj
-- name    : PositivityTheory.HtPt.Ri.hasLen_of_surj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:36:01.764865+00:00
-- url     : https://prove2.me/theorems/ef7d5f47-e213-4aaf-a4a6-cd4347d5733b
-- title:
--   Ri: has Len of surj
-- statement:
--   The Ri construction uses the has Len of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HasLenOfSurj.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HasLenOfSurj.lean#L19-L23

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_72.hex_27.Def_ReciprocityTheory_DualLattices_SqIdeal
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
import Definitions.hex_25.hex_b1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfSurj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}

theorem PositivityTheory.HtPt.Ri.hasLen_of_surj {M : Type} [AddCommGroup M] [Module R M] (φ : R →ₗ[R] M)
    (hφ : Function.Surjective φ) (c : R) (hk : LinearMap.ker φ = Ideal.span {c}) :
    HasLen v R M (v (algebraMap R C c)) := by sorry
