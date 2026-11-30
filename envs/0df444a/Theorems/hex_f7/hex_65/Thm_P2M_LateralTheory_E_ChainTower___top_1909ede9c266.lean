-- Prove2me | Theorems.hex_f7.hex_65.Thm_P2M_LateralTheory_E_ChainTower___top_1909ede9c266
-- name    : P2M_LateralTheory_E_ChainTower___top_1909ede9c266
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:08:36.248877+00:00
-- url     : https://prove2.me/theorems/f7650d80-75a5-5df9-bf4b-97b76f6a3f75
-- title:
--   P2 M Lateral Theory E Chain Tower   top 1909ede9c266: P2 M Lateral Theory E Chain Tower   top 1909ede9c266
-- statement:
--   The P2 M Lateral Theory E Chain Tower   top 1909ede9c266 construction uses the P2 M Lateral Theory E Chain Tower   top 1909ede9c266 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChainTower.lean#L62-L66

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]

theorem P2M_LateralTheory_E_ChainTower___top_1909ede9c266 {A M : CochainComplex C ℤ} {m n : ℤ} (hm : m + 1 = n) (z : Cochain A M m) (s e d : ℤ) (he : s + m = e)
    (hd : s + n = d) (hz : ∀ q (h : s + 1 + m = q), z.v (s + 1) q h = 0 ∨ A.d s (s + 1) = 0) :
    (δ m n z).v s d hd = z.v s e he ≫ M.d e d := by sorry

alias «LateralTheory».«E».«ChainTower».«δ_top» := P2M_LateralTheory_E_ChainTower___top_1909ede9c266
