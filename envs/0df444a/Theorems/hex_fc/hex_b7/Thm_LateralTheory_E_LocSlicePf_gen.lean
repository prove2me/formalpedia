-- Prove2me | Theorems.hex_fc.hex_b7.Thm_LateralTheory_E_LocSlicePf_gen
-- name    : LateralTheory.E.LocSlicePf.gen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:41:13.52553+00:00
-- url     : https://prove2.me/theorems/fcb70a32-a4db-5f41-ae36-d8d1d2dfef74
-- title:
--   Loc Slice Pf: gen
-- statement:
--   The Loc Slice Pf construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices.lean#L60-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocalSlices.lean#L60-L69

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf
variable {C D : Type*} [Category* C] [Category* D]
variable [Abelian C] [Abelian D]

theorem LateralTheory.E.LocSlicePf.gen (P : C ⥤ D) [P.Additive] [P.PreservesInjectiveObjects] [P.PreservesHomology]
    {A : Type*} [Category* A] [Abelian A] (E : D ⥤ A) [E.Additive] {F G : C}
    (I : InjectiveResolution F) (J : InjectiveResolution G) (e : P.obj F ≅ P.obj G) (n : ℤ) :
    Nonempty ((((P ⋙ E).mapHomologicalComplex _).obj I.cochainComplex).homology n ≅
      (((P ⋙ E).mapHomologicalComplex _).obj J.cochainComplex).homology n) := by sorry
