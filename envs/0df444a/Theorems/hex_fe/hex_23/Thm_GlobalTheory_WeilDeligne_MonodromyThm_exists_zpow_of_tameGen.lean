-- Prove2me | Theorems.hex_fe.hex_23.Thm_GlobalTheory_WeilDeligne_MonodromyThm_exists_zpow_of_tameGen
-- name    : GlobalTheory.WeilDeligne.MonodromyThm.exists_zpow_of_tameGen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:53:15.336261+00:00
-- url     : https://prove2.me/theorems/fe23e050-316f-5a73-8786-28718e17a3eb
-- title:
--   Monodromy Thm: exists zpow of tame Gen
-- statement:
--   The Monodromy Thm construction uses the exists zpow of tame Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L186-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilDeligneParamMonodromyEqZeroIff.lean#L186-L197

import Mathlib
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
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
open GlobalTheory.WeilDeligne.MonodromyThm
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.WeilDeligne.MonodromyThm.exists_zpow_of_tameGen {g : Ine (F := E) A} (hγ : Formalism.BasicNotions.TameGenAt A (g : G E Ω))
    (S : Subgroup (Ine (F := E) A)) [S.Normal] (hS : IsOpen (S : Set (Ine (F := E) A)))
    (hW : (Wild E A).subgroupOf (Ine (F := E) A) ≤ S) (σ : Ine (F := E) A) :
    ∃ k : ℤ, (g ^ k)⁻¹ * σ ∈ S := by sorry
