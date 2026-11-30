-- Prove2me | Theorems.hex_de.hex_fd.Thm_GlobalTheory_SmallRankMass_exists_bounded_basis
-- name    : GlobalTheory.SmallRankMass.exists_bounded_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:40:49.517031+00:00
-- url     : https://prove2.me/theorems/defd6989-f843-55de-9330-f65262e896e2
-- title:
--   Small Rank Mass: exists bounded basis
-- statement:
--   The Small Rank Mass construction uses the exists bounded basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L113-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L113-L149

import Mathlib
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
import Theorems.hex_2a.hex_12.Thm_GlobalTheory_ClassCount_exists_bounded_basis
import Theorems.hex_f4.hex_30.Thm_GlobalTheory_RootClassCount_exists_bounded_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Submodule
open ReciprocityTheory.ChartRestriction.G.FD (herm cc fdeg rdE)
open Formalism.MainNotions.StandardLattice (stdForm stdLat)
open Formalism.HermitianLatticesTheory (gmap isom genus)
open GlobalTheory GlobalTheory.SmallRankMass
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
open ShortVectors

theorem GlobalTheory.SmallRankMass.exists_bounded_basis {n : ℕ} (hn : 1 ≤ n) (Λ : Submodule (𝓞 E) (Fin n → E)) (hfg : Λ.FG)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (herm 1 x y))
    (hdual : ∀ x, (∀ y ∈ Λ, IsIntegral ℤ (herm 1 x y)) → x ∈ Λ) :
    ∃ v : Fin n → Fin n → E, (∀ i, v i ∈ Λ) ∧ LinearIndependent E v ∧
      ∀ (σ : E →+* ℂ) (i k : Fin n), ‖σ (herm 1 (v i) (v k))‖ ≤ 2 * (fdeg E : ℝ) * n ^ 2 * rdE E ^ 2 := by sorry
