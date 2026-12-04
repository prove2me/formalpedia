-- Prove2me | Theorems.hex_f0.hex_d5.Thm_GlobalTheory_WeilDeligne_unr_wdOf_iff
-- name    : GlobalTheory.WeilDeligne.unr_wdOf_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:30.996847+00:00
-- url     : https://prove2.me/theorems/f0d55452-aa10-59e8-b8e2-933f3c8bfc9e
-- title:
--   Weil Deligne: unr wd Of iff
-- statement:
--   The Weil Deligne construction uses the unr wd Of iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L384-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L384-L386

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Theorems.hex_6b.hex_69.Thm_GlobalTheory_WeilDeligne_IsMonodromy_unr_wdOf_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
open MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]
variable {r : G E Ω →* GL n (Qbar l)}
variable (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ)
  (hr : Continuous fun g => (r g : Matrix n n (Qbar l)))
include hr

theorem GlobalTheory.WeilDeligne.unr_wdOf_iff : (wdOf h hl ι r).unr ↔ ∀ σ ∈ Ine (F := E) A, r σ = 1 := by sorry
