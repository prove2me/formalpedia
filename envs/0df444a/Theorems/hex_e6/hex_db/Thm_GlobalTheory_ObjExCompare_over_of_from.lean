-- Prove2me | Theorems.hex_e6.hex_db.Thm_GlobalTheory_ObjExCompare_over_of_from
-- name    : GlobalTheory.ObjExCompare.over_of_from
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:07.018492+00:00
-- url     : https://prove2.me/theorems/e6db3eb0-cf1f-5db2-a007-350d6f9f003b
-- title:
--   Obj Ex Compare: over of from
-- statement:
--   The Obj Ex Compare construction uses the over of from property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L341-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L341-L362

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}

theorem GlobalTheory.ObjExCompare.over_of_from {C : FC} {s : Scale} {H : Host R} (hK : H.ccK = ⊤)
    (a b : ℕ → ℤ) {M : ℕ} (c : Fin M → Fin (R.k - 2) → Bool) (hc : Function.Injective c)
    {off : ℕ → ℕ → ℝ} {u0 : R.A} {p : Pt C} (hs : p.L.sc = s)
    (hF : p.From H (fun t => a t.val) (fun t => b t.val) c u0.val) (hB : BsCanon p)
    (hoff : ∀ (j : ℕ) (t : G.HH p.D), p.ta.Gx.off j (false, t) = off j t.val)
    (S : Finset ℕ) (hS : ∀ l, l ∈ S ↔ ∃ u, (p.D.mem u).A.T = l) (hcp : ∀ l ∈ S, Nat.Coprime l H.QS)
    (hh : (⟨p.D.R, p.D.host⟩ : Σ R' : Ranks, Host R') = ⟨R, hostAt H hK u0 S hcp⟩) :
    ∃ T : codeOf c hc → ℕ, Over p s H hK Arith.bsH a b (codeOf c hc) off u0 T := by sorry
