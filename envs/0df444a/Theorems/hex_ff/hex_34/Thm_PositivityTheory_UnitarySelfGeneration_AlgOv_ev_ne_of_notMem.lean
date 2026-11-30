-- Prove2me | Theorems.hex_ff.hex_34.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_ev_ne_of_notMem
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.ev_ne_of_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:39:03.717467+00:00
-- url     : https://prove2.me/theorems/ff347018-2dc8-4f6a-8520-5df86bd09b77
-- title:
--   Alg Ov: ev ne of not Mem
-- statement:
--   The Alg Ov construction uses the ev ne of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L63-L74

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.ev_ne_of_notMem {y : (Σ k, ι k) → Ω} {f : MRing ι} {d : K → ℕ} (hd : IsMultiHomog f d)
    (hf : f ∉ mCoordIdeal y) (t : K → Ω) (ht : ∀ k, t k ≠ 0) : aeval (fun p => y p / t p.1) f ≠ 0 := by sorry
