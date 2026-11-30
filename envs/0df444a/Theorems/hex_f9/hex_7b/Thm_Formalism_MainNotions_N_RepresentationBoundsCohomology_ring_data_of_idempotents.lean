-- Prove2me | Theorems.hex_f9.hex_7b.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_ring_data_of_idempotents
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.ring_data_of_idempotents
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:05:35.749496+00:00
-- url     : https://prove2.me/theorems/f97b54f2-462a-5925-898d-aef29459977f
-- title:
--   Representation Bounds Cohomology: ring data of idempotents
-- statement:
--   The Representation Bounds Cohomology construction uses the ring data of idempotents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingDataOfIdempotents.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingDataOfIdempotents.lean#L88-L112

import Definitions.hex_1e.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_DistinctEigenvalueCornerPerturbationOfBlocks
import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.NG
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.ring_data_of_idempotents (hN : NormAt N r ρ π)
    (hG1 : ∀ (γ : GE N) (k : ℕ), (fun x : N.X i => ((rO N i r x γ).charpolyRev).coeff k) ∈ N.T i)
    (hres : Submodule.span (kk N i)
      (Set.range (mapM (IsLocalRing.residue (N.O i)) (rhoO N i ρ π))) = ⊤)
    (g0 : GE N) (eB e₁ s : N.X i → MatN N i)
    (hI : IdemHyp (N.O i) (N.T i) (repX N r) π (blk R) eB e₁)
    (hX : DistinctEigenvalueCornerPerturbation (N.O i) (N.T i) (repX N r) π R.t g0 eB s) :
    ∃ D : RingData (N.O i) (N.X i) (Fin R.nV) (GE N) R.t (blk R),
      RingDef (N.O i) (N.T i) (repX N r) π (chiU N i 1) (epsU N i) g0 eB e₁ s D ∧
      vcc (N.T i) (N.Z i : Set (N.X i)) (D.p D.π') =
        Module.length (N.O i) (N.O i ⧸ ccAt (N.T i) (N.Z i) π) ∧
      ∃ (_ : IsNoetherian D.R' D.R') (_ : ∀ x', IsScalarTower D.T' D.R' (EvalSp (N.O i) (Fin R.nV) D.R' x'))
        (_ : ∀ k, SMulCommClass D.R' (N.O i) (blockRestrictedRepresentationType (blk R) D.ρk k))
        (_ : ∀ k, IsScalarTower D.T' D.R' (blockRestrictedRepresentationType (blk R) D.ρk k))
        (_ : ∀ k, IsScalarTower (N.O i) D.R' (blockRestrictedRepresentationType (blk R) D.ρk k)),
        LocalToDisplayFree (N.O i) (N.X i) D.X' (N.T i) (N.Z i : Set (N.X i)) D.p (Fin R.nV) D.R' D.T'
          (GE N) D.r D.χ D.E D.e₁ D.δ D.π' R.t (one_le_letterBlockLength R) (blk R) D.ρk D.δO := by sorry
