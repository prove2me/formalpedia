-- Prove2me | Theorems.hex_eb.hex_43.Thm_UpperTheory_GalC_Alg_act_eq_zero_of_qK
-- name    : UpperTheory.GalC.Alg.act_eq_zero_of_qK
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:21:11.483368+00:00
-- url     : https://prove2.me/theorems/eb43a58b-f778-5bf3-be65-e501b2ee5fee
-- title:
--   Alg: act eq zero of q K
-- statement:
--   The Alg construction uses the act eq zero of q K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L178-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/ActEqZeroOfQK.lean#L178-L186

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Alg
open Formalism.BasicNotions TensorProduct
variable {O X M : Type} [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M]
  (T : Subalgebra O (X → O)) (act : T →ₐ[O] Module.End O M) (S : Set X)

theorem UpperTheory.GalC.Alg.act_eq_zero_of_qK {v : FractionRing O ⊗[O] M} (hv : qK T act S v = 0) (f : T)
    (hf : ∀ y, y ∉ S → (f : X → O) y = 0) : (act f).baseChange (FractionRing O) v = 0 := by sorry
