-- Prove2me | Theorems.hex_fd.hex_27.Thm_GlobalTheory_PushIntegral_map_pushL_mem_FFV
-- name    : GlobalTheory.PushIntegral.map_pushL_mem_FFV
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:01:00.720041+00:00
-- url     : https://prove2.me/theorems/fd271957-cb7e-5179-8ac8-2c996e28bb96
-- title:
--   Push Integral: map push L mem FFV
-- statement:
--   The Push Integral construction uses the map push L mem FFV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MemRangeOfIsIntegral.lean#L107-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/MemRangeOfIsIntegral.lean#L107-L122

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_81.hex_54.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PushMemHarmK
import Definitions.hex_66.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ColumnMapShift
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_22.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemRangeOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PushIntegral

theorem GlobalTheory.PushIntegral.map_pushL_mem_FFV : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (c : Coeff l) (n : ℕ) (Λ : GenLat E n) (w : (E →+* ℂ) × ℕ → ℕ) (P : MvPolynomial (LtN Dw n) c.F), P ∈ harmL c Λ w → ∀ (T : CDVR) (io : c.F →+* T.Fr) (k : ℕ) (ga : Matrix (Fin n) (Fin n) E), IsUnit (k : T.V) → (∀ i j, ∑ b, IsCMField.complexConj E (ga b i) * ga b j = if i = j then 1 else 0) → (∀ v ∈ Λ.La, (k : E) • ga.mulVec v ∈ stdLat E n) → MvPolynomial.map io (pushL c ga P) ∈ FFV (Dw := Dw) T w n ∧ pushL c 1 P = P ∧ ∀ m : ℕ, pushL c ((m : E) • ga) P = MvPolynomial.C ((m : c.F) ^ P.totalDegree) * pushL c ga P := by sorry
