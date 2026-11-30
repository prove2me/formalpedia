-- Prove2me | Theorems.hex_db.hex_c4.Thm_GlobalTheory_CubCompare_typings_agree
-- name    : GlobalTheory.CubCompare.typings_agree
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:20:45.859597+00:00
-- url     : https://prove2.me/theorems/dbc4813a-8f9d-54f6-9b9f-4049cac83b1e
-- title:
--   Cub Compare: typings agree
-- statement:
--   The Cub Compare construction uses the typings agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L701-L742
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsUniqueRigMulRight.lean#L701-L742

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}

theorem GlobalTheory.CubCompare.typings_agree (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] :
    (∃ E : CP G ≃ CubSym G, ∀ P, (E P).L = P.L ∧ (E P).cub ≍ P.c ∧ (E P).sym ≍ P.sym ∧ E P = toCubSym P) ∧
    (∀ (S' : Scheme.{0}) (G' : Over S') [GrpObj G'] [IsCommMonObj G'] (P' : CP G') (P : CP G),
      (∀ (m : CubeMap G' G) (w), IsCPMap P' P m.e m.F (cubeMap_over m) w ↔ IsCubSymIso m (toCubSym P') (toCubSym P) w) ∧
      ∀ (f : S' ⟶ S) (F : G'.left ⟶ G.left) (hw) (w), IsCPMap P' P f F hw w ↔
        ∃ mul : ∀ (T : Over S') (x y : T ⟶ G'), toBase hw (x * y) = toBase hw x * toBase hw y,
          IsCubSymIso (cubeMapOf mul) (toCubSym P') (toCubSym P) w) ∧
    (∀ (H : Over S) [GrpObj H] [IsCommMonObj H] (i : H ⟶ G) [IsMonHom i],
      (∀ (L : RigLB G) (c : CubicalStr G L),
        (∃ E : BiTriv c i ≃ {s // IsBiextTriv c i s}, ∀ a, (E a).1 = a.s) ∧
        ∃ E : CubTriv c i ≃ {σ // IsCubTriv c i σ}, ∀ a, RigMul L i a.s (E a).1) ∧
      ∀ (P : CP G) (a : CubTriv P.c i) (σ), RigMul P.L i a.s σ → (a.Even ↔ IsEven (toCubSym P) i σ)) ∧
    (∀ (L : RigLB G) (c : CubicalStr G L) (N : ℕ) (T : Over S) (x y : T ⟶ G) (ζ),
      CubWeil c N x y ζ ↔ IsPairing c N x y ζ) ∧
    ∀ (X : Type) [AddCommGroup X],
      (∀ (i : splitTorus S X ⟶ G) (χ : X) (V) (u), IsWeight i χ V u ↔ IsStable i V ∧ IsWt i V u χ) ∧
      (∀ (B : Over S) [GrpObj B] (i : splitTorus S X ⟶ G) (q : G ⟶ B), IsTorusExt i q ↔
        Module.Free ℤ X ∧ Module.Finite ℤ X ∧
          ∃ Q : TQ G X, (⟨Q.B, Q.grp, Q.i, Q.q⟩ : Σ (B : Over S) (_ : GrpObj B), (splitTorus S X ⟶ G) × (G ⟶ B)) =
            ⟨B, inferInstance, i, q⟩) ∧
      ∀ Q : TQ G X, haveI := Q.i_hom; haveI := Q.q_hom
        (∀ (P : CP G) (M : CP Q.B) (w), (∃ D : Q.Desc P, (⟨D.M, D.w⟩ : Σ M : CP Q.B, LB.Iso P.L.L (M.L.L.pull Q.q.left)) =
            ⟨M, w⟩) ↔ ∃! p : LB.Gen (lamOn Q.i P.L.L) × LB.Gen (P.L.L.pull Q.i.left),
          IsBiextTriv P.c Q.i p.1 ∧ IsCubTriv P.c Q.i p.2 ∧ IsEven (toCubSym P) Q.i p.2 ∧ Induces Q.i p.2 p.1 ∧
            IsCubSymDescent (toCubSym P) Q.i p.1 p.2 Q.q (toCubSym M) w) ∧
        ∀ (N : LB Q.B.left) (χ : X), N.IsLB →
          (∀ u, Q.GenWt N u χ ↔ IsWeightGen Q.i χ N (K := PUnit) (fun _ => Q.q.left) (fun _ => 1) u) ∧
          (IsWeightBundle Q.i Q.q χ N ↔ ∃ u, Q.GenWt N u (-χ)) := by sorry
