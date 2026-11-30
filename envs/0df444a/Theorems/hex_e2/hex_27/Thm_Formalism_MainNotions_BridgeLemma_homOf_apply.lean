-- Prove2me | Theorems.hex_e2.hex_27.Thm_Formalism_MainNotions_BridgeLemma_homOf_apply
-- name    : Formalism.MainNotions.BridgeLemma.homOf_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:12.225133+00:00
-- url     : https://prove2.me/theorems/e227d860-5048-50a1-ae55-432d37b10252
-- title:
--   Bridge Lemma: hom Of apply
-- statement:
--   The Bridge Lemma construction uses the hom Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyProjectorSectionLocal.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyProjectorSectionLocal.lean#L24-L25

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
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
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.MainNotions.BridgeLemma.homOf_apply (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (h : IsURepOn (UJset ε) σ)
    (g : Formalism.REAL.UJ ε) : homOf σ h g = σ (umat g) := by sorry
