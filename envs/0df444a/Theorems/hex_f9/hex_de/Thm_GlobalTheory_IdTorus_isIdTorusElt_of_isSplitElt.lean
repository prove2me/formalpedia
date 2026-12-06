-- Prove2me | Theorems.hex_f9.hex_de.Thm_GlobalTheory_IdTorus_isIdTorusElt_of_isSplitElt
-- name    : GlobalTheory.IdTorus.isIdTorusElt_of_isSplitElt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:22:48.902052+00:00
-- url     : https://prove2.me/theorems/f9de68ba-d8e4-5d1a-b0d8-0109ea0cc315
-- title:
--   Id Torus: is Id Torus Elt of is Split Elt
-- statement:
--   The Id Torus construction uses the is Id Torus Elt of is Split Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElement.lean#L59-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElement.lean#L59-L145

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_3d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IdTorus.isIdTorusElt_of_isSplitElt {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
    (h : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (S : Finset (Fin r)) (u : Fin r → ℝ)
    {a : GAd σ J} (ha : IsSplitElt σ J X Y S u a) :
    IsIdTorusElt σ J X Y (fun k => archUnit F E (stepSum S u k)) a := by sorry
