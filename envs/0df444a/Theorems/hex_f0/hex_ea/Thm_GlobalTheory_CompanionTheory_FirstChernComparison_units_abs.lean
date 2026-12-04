-- Prove2me | Theorems.hex_f0.hex_ea.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_units_abs
-- name    : GlobalTheory.CompanionTheory.FirstChernComparison.units_abs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:16:17.640897+00:00
-- url     : https://prove2.me/theorems/f0ea38e0-4c7e-59c5-8243-8ab8e230152a
-- title:
--   First Chern Comparison: units abs
-- statement:
--   The First Chern Comparison construction uses the units abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L186-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L186-L192

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X}
variable (k : Bool) (n : ℕ)

theorem GlobalTheory.CompanionTheory.FirstChernComparison.units_abs {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂] (t₁ : A₁ →* B₁) (t₂ : A₂ →* B₂)
    (f : A₁ →+* A₂) (g : B₁ →+* B₂) (h : ∀ x, g (t₁ x) = t₂ (f x)) (wa : A₁ˣ) (wb wc : A₂ˣ) :
    Units.map g.toMonoidHom (Units.map t₁ wa) * Units.map t₂ wb * (Units.map t₂ wc)⁻¹ =
      Units.map t₂ (Units.map f.toMonoidHom wa * wb * wc⁻¹) := by sorry
