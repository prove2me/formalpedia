-- Prove2me | Theorems.hex_ed.hex_9f.Thm_UpperTheory_V_Loc_lemma2a
-- name    : UpperTheory.V.Loc.lemma2a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:29:58.618522+00:00
-- url     : https://prove2.me/theorems/ed9f1859-ee28-531a-a4d4-143dee28c5f8
-- title:
--   Loc: lemma2a
-- statement:
--   The Loc construction uses the lemma2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ScalarMap.lean#L157-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/ScalarMap.lean#L157-L193

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_33.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KisinCrTrivial
import Definitions.hex_ba.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_UnivEx
import Definitions.hex_ba.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtCompl
import Definitions.hex_5a.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_RtPoints
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ExistsEps
import Definitions.hex_e8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDiag
import Definitions.hex_f5.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_ScalarMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.Published IsLocalRing Polynomial

theorem UpperTheory.V.Loc.lemma2a :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (C : Type) [CommRing C] [Algebra O C] (r : GQ l →* GG 3 C), D.On U r → (∀ s ∈ Iq l, (r s).mat.charpoly = ∏ a, (X - Polynomial.C (algebraMap O C (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ a s)))) ∧ ∀ s : Fin 3 → GQ l, (∀ a, s a ∈ Iq l) → ((r (s 0)).mat - Matrix.scalar _ (algebraMap O C (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ 0 (s 0)))) * ((r (s 1)).mat - Matrix.scalar _ (algebraMap O C (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ 1 (s 1)))) * ((r (s 2)).mat - Matrix.scalar _ (algebraMap O C (UpperTheory.V.UnitaryThreeInertia.psi D.Ψ 2 (s 2)))) = 0 := by sorry
