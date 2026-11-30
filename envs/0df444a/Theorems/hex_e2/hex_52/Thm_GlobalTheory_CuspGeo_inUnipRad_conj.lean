-- Prove2me | Theorems.hex_e2.hex_52.Thm_GlobalTheory_CuspGeo_inUnipRad_conj
-- name    : GlobalTheory.CuspGeo.inUnipRad_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:47:10.836101+00:00
-- url     : https://prove2.me/theorems/e2523ea5-3368-55ab-9135-2d8a36fdadc4
-- title:
--   Cusp Geo: in Unip Rad conj
-- statement:
--   The Cusp Geo construction uses the in Unip Rad conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RationalConjUnipotentRadicalIsotropic.lean#L21-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RationalConjUnipotentRadicalIsotropic.lean#L21-L40

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalConjUnipotentRadicalIsotropic
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.S Formalism.UG
open GlobalTheory GlobalTheory.CuspGeo

theorem GlobalTheory.CuspGeo.inUnipRad_conj (I : AutInst) {A : Type} [CommRing A] (s : A →+* A) (JA : Matrix (Fin I.n) (Fin I.n) A)
    (WA WA' : Submodule A (Fin I.n → A)) (g gi m : Matrix (Fin I.n) (Fin I.n) A) (hgi : gi * g = 1)
    (hU : ∀ x y, hform s JA (g *ᵥ x) (g *ᵥ y) = hform s JA x y) (h1 : ∀ x ∈ WA, g *ᵥ x ∈ WA')
    (h2 : ∀ y ∈ WA', ∃ x ∈ WA, y = g *ᵥ x) (hm : I.InUnipRad s JA WA' m) :
    I.InUnipRad s JA WA (gi * m * g) := by sorry
