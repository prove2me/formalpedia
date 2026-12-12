-- Prove2me | Theorems.hex_f9.hex_41.Thm_Formalism_MainNotions_Proposition5Numerics_homComp_rename
-- name    : Formalism.MainNotions.Proposition5Numerics.homComp_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T05:45:40.871582+00:00
-- url     : https://prove2.me/theorems/f9417184-7a9a-5ac1-be7e-0891aa199643
-- title:
--   Proposition5 Numerics: hom Comp rename
-- statement:
--   The Proposition5 Numerics construction uses the hom Comp rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/HomCompRename.lean#L28-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/HomCompRename.lean#L28-L54

import Definitions.hex_37.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembAlgF
import Definitions.hex_55.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembLabF
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {R : Type} [CommRing R] {ι κ : Type} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.homComp_rename (f : κ × Fin n → ι × Fin n) (δ : ι → ℕ) (G : MvPolynomial (κ × Fin n) R) :
    ∃ G' : MvPolynomial (κ × Fin n) R, G'.support ⊆ G.support ∧ rename f G' = homComp δ (rename f G) := by sorry
