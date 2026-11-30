-- Prove2me | Theorems.hex_fc.hex_b0.Thm_LateralTheory_E_BinPf_hkpull_comp
-- name    : LateralTheory.E.BinPf.hkpull_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:19.688484+00:00
-- url     : https://prove2.me/theorems/fcb0f29e-c33e-519d-8e13-0b829af4c0df
-- title:
--   Bin Pf: hkpull comp
-- statement:
--   The Bin Pf construction uses the hkpull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L30-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClsBiprodEqZero.lean#L30-L34

import Definitions.hex_3c.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ProdAcycPf
import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BinPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

theorem LateralTheory.E.BinPf.hkpull_comp {R : Type} [CommRing R] {K L M : Cx R} (f : K ⟶ L) (g : L ⟶ M) (F : Shv R) (n : ℤ)
    (x : HK R M F n) : HK.pull R (f ≫ g) F n x = HK.pull R f F n (HK.pull R g F n x) := by sorry
