-- Prove2me | Theorems.hex_f3.hex_aa.Thm_GlobalTheory_SatInd_guMap_val
-- name    : GlobalTheory.SatInd.guMap_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:32:09.906746+00:00
-- url     : https://prove2.me/theorems/f3aab578-956e-5c5f-a449-1bc0a27505a0
-- title:
--   Sat Ind: gu Map val
-- statement:
--   The Sat Ind construction uses the gu Map val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GEquivIntL.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GEquivIntL.lean#L33-L36

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.AUTREP Formalism.UG ReciprocityTheory.Aut
open GlobalTheory GlobalTheory.SatInd
variable {K : Type} [Field K]

theorem GlobalTheory.SatInd.guMap_val (g : K ≃+* K) {σ σ' : K →+* K} (hg : ∀ x, g (σ x) = σ' (g x)) {n : ℕ}
    (y : GU σ n) :
    (((guMap g hg n y : GU σ' n) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      ((y : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map g := by sorry
