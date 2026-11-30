-- Prove2me | Theorems.hex_dc.hex_f4.Thm_GlobalTheory_KeyOriginCut_TorsorField_exists_eq_comp
-- name    : GlobalTheory.KeyOriginCut.TorsorField.exists_eq_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:47:23.381331+00:00
-- url     : https://prove2.me/theorems/dcf413d9-1126-5728-b80b-5cb157359232
-- title:
--   Torsor Field: exists eq comp
-- statement:
--   The Torsor Field construction uses the exists eq comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGalois.lean#L42-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZmodTorsorFieldEqProdGalois.lean#L42-L62

import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_ba.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairSplitSum
import Definitions.hex_0d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZmodTorsorFieldEqProdGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginCut GlobalTheory.KeyOriginCut.TorsorField
variable {K M : Type} [Field K] [CommRing M] [Algebra K M] {q : ℕ}

theorem GlobalTheory.KeyOriginCut.TorsorField.exists_eq_comp [NeZero q] {Ω : Type} [Field Ω] [Algebra K Ω]
    (act : Multiplicative (ZMod q) →* (M ≃ₐ[K] M)) (hbij : Function.Bijective (galMap act))
    (x y : M →ₐ[K] Ω) : ∃ g, y = x.comp (act g).toAlgHom := by sorry
