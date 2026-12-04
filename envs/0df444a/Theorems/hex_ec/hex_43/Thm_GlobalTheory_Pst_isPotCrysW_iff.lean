-- Prove2me | Theorems.hex_ec.hex_43.Thm_GlobalTheory_Pst_isPotCrysW_iff
-- name    : GlobalTheory.Pst.isPotCrysW_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:08:40.234361+00:00
-- url     : https://prove2.me/theorems/ec430f7c-cb01-5908-8b49-77806a9b3a32
-- title:
--   Pst: is Pot Crys W iff
-- statement:
--   The Pst construction uses the is Pot Crys W iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalWdSpace.lean#L277-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalWdSpace.lean#L277-L278

import Mathlib
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (pl : HeightOneSpectrum (𝓞 E) → ValuationSubring Ω)
  (br : ∀ w : HeightOneSpectrum (𝓞 E), w ∈ placesOver E l → LocBridge l E Ω (Dec (F := E) (pl w)) O)
  {a : ℕ} (r : G E Ω →* GL (Fin a) (Om l))

theorem GlobalTheory.Pst.isPotCrysW_iff {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ placesOver E l) :
    IsPotCrysW P pl br r w ↔ IsPotCrysAt P (br w hw) (resDec pl r w) := by sorry
