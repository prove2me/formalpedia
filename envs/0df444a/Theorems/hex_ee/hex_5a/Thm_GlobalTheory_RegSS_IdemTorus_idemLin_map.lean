-- Prove2me | Theorems.hex_ee.hex_5a.Thm_GlobalTheory_RegSS_IdemTorus_idemLin_map
-- name    : GlobalTheory.RegSS.IdemTorus.idemLin_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:04:07.416835+00:00
-- url     : https://prove2.me/theorems/ee5aa656-6946-4923-8670-6f0c72d47a06
-- title:
--   Idem Torus: idem Lin map
-- statement:
--   The Idem Torus construction uses the idem Lin map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusOfIdempotentFamily.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitSubtorusOfIdempotentFamily.lean#L50-L53

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  [DecidableEq ι]

theorem GlobalTheory.RegSS.IdemTorus.idemLin_map {B : Type} [CommRing B] (g : A →+* B) (p : ι → Matrix n n A) (c : ι → A) :
    (idemLin p c).map g = idemLin (fun k => (p k).map g) (fun k => g (c k)) := by sorry
