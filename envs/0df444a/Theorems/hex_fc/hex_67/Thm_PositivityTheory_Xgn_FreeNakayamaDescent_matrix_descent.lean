-- Prove2me | Theorems.hex_fc.hex_67.Thm_PositivityTheory_Xgn_FreeNakayamaDescent_matrix_descent
-- name    : PositivityTheory.Xgn.FreeNakayamaDescent.matrix_descent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:38:09.800218+00:00
-- url     : https://prove2.me/theorems/fc671816-0dc2-469e-a67c-2d05c361a115
-- title:
--   Free Nakayama Descent: matrix descent
-- statement:
--   The Free Nakayama Descent construction uses the matrix descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FreeModuleNakayamaDescent.lean#L108-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/FreeModuleNakayamaDescent.lean#L108-L128

import Mathlib
import Definitions.hex_be.hex_6e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FreeModuleNakayamaDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FreeNakayamaDescent
open TensorProduct Module
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem PositivityTheory.Xgn.FreeNakayamaDescent.matrix_descent (F k A n ι : Type) [Field F] [Field k] [CommRing A]
    [Algebra F k] [Algebra F A] [Fintype n] [DecidableEq n] [Fintype ι] (b : Basis ι F A)
    (φ : A →ₐ[F] Matrix n n F) (r : ℕ) (x : Fin r → n → k)
    (hli : LinearIndependent k
      (fun q : Fin r × ι => ((φ (b q.2)).map (algebraMap F k)).mulVec (x q.1)))
    (hsp : Submodule.span k (Set.range fun q : Fin r × ι =>
      ((φ (b q.2)).map (algebraMap F k)).mulVec (x q.1)) = ⊤) :
    ∃ x0 : Fin r → n → F, LinearIndependent F (fun q : Fin r × ι => (φ (b q.2)).mulVec (x0 q.1)) ∧
      Submodule.span F (Set.range fun q : Fin r × ι => (φ (b q.2)).mulVec (x0 q.1)) = ⊤ := by sorry
