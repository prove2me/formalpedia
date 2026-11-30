-- Prove2me | Theorems.hex_dc.hex_02.Thm_GlobalTheory_SmallRankMass_mass_small
-- name    : GlobalTheory.SmallRankMass.mass_small
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:00:15.025183+00:00
-- url     : https://prove2.me/theorems/dc022f07-72cb-5804-91ca-c92507f5713a
-- title:
--   Small Rank Mass: mass small
-- statement:
--   The Small Rank Mass construction uses the mass small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L205-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBoundedBasis.lean#L205-L254

import Mathlib
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_02.hex_3c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_MassTelescope
import Definitions.hex_7d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMassUpperBound
import Definitions.hex_4f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPositiveAdd
import Definitions.hex_64.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBoundedBasis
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
omit [IsCMField E]

theorem GlobalTheory.SmallRankMass.mass_small [StarRing E] (hK : Formalism.HermitianLatticesTheory.IsCMUnram E) (hv : 1 ≤ Formalism.HermitianLatticesTheory.vInv E) {n : ℕ} (h1 : 1 ≤ n)
    (h2 : n ≤ 2) :
    Formalism.HermitianLatticesTheory.mass (Formalism.HermitianLatticesTheory.massTelescope_form E n) (Formalism.HermitianLatticesTheory.massTelescope_lat E n) ≤
      (20 * (Formalism.HermitianLatticesTheory.fDeg E : ℝ) * (2 * Formalism.HermitianLatticesTheory.vInv E) ^ 2) ^ (16 * Formalism.HermitianLatticesTheory.fDeg E) := by sorry
