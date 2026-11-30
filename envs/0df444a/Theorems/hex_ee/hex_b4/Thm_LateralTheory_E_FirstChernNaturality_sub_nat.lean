-- Prove2me | Theorems.hex_ee.hex_b4.Thm_LateralTheory_E_FirstChernNaturality_sub_nat
-- name    : LateralTheory.E.FirstChernNaturality.sub_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:50.85139+00:00
-- url     : https://prove2.me/theorems/eeb44309-311f-5adf-af87-6caa9cadcf24
-- title:
--   First Chern Naturality: sub nat
-- statement:
--   The First Chern Naturality construction uses the sub nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FirstChernNaturality.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FirstChernNaturality.lean#L43-L47

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_7e.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_FirstChernNaturality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.FirstChernNaturality
variable {R : Type} [CommRing R]

theorem LateralTheory.E.FirstChernNaturality.sub_nat {E E' : Spc} (f : E ⟶ E') {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (j l : ℕ) (h : j + l ≤ N) :
    (f.app (op (SimplexCategory.mk l))).app (op U) (x.sub j l h) =
      Sx.sub (E := E') ((f.app (op (SimplexCategory.mk N))).app (op U) x) j l h := by sorry
