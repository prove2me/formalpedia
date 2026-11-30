-- Prove2me | Theorems.hex_df.hex_57.Thm_RH_Transport_PhysicalHigh_actual_nonfloor_cube_norm_at_08749570697994
-- name    : RH.Transport.PhysicalHigh.actual_nonfloor_cube_norm_at_08749570697994
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:48:37.054533+00:00
-- url     : https://prove2.me/theorems/df570275-d4d6-44d3-bd0f-7d5393dfae01
-- title:
--   Nonfloor cube norm bound at the retuned GRH scales
-- statement:
--   At the literal retuned scales, the actual nonfloor cube contribution satisfies the stated norm bound under the detector, moment and explicit error-budget hypotheses.
-- source:
--   https://prove2.me/theorems/46e66f1e-1703-4eb1-bf87-7d4008d868b5

import Mathlib
import Definitions.hex_2d.hex_47.Def_HeckeSevenEighths
import Definitions.hex_55.hex_f5.Def_OAIHecke78B008
import Definitions.hex_84.hex_e8.Def_OAIHecke78B016
import Definitions.hex_9f.hex_09.Def_OAIHecke78B019
import Definitions.hex_33.hex_5f.Def_OAIHecke78B021
import Definitions.hex_5d.hex_0d.Def_OAIHecke78B022
import Definitions.hex_12.hex_6c.Def_OAIHecke78B023
import Definitions.hex_4e.hex_4a.Def_OAIHecke78B024
import Definitions.hex_0d.hex_be.Def_OAIHecke78B026
import Definitions.hex_18.hex_20.Def_OAIHecke78B027
import Definitions.hex_90.hex_13.Def_OAIHecke78B028
import Definitions.hex_b0.hex_87.Def_Transport_Geometry
import Definitions.hex_76.hex_10.Def_Transport_LocalBounds
import Definitions.hex_97.hex_bb.Def_Transport_SupportedMass
set_option autoImplicit false

namespace RH.Transport.PhysicalHigh

noncomputable section

open scoped Classical BigOperators Topology ContDiff

open Filter Set

open OAI OAI.SevenEighths

open ProbeHighRowFamily

open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary

open ProbeRaySlots HeckeDetectorPhysicalSelection HeckeDetectorAmplitudeFirst HeckeDetectorFiberPartition

local notation "O" => HeckeFamily.O

variable (M : Ideal O) [NeZero M]

local instance instFiniteQuotientOIdeal_transport_actual_nonfloor_cube_norm : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

variable (H : Subgroup (O ⧸ M)ˣ) (hH : RayOrthogonality.globalUnits M≤ H)

theorem actual_nonfloor_cube_norm_at_08749570697994 (N n : ℕ) (e eps c b A R dmin dmax rmin τ ε κ cost mesh margin loss : ℝ)
    (he : 0< e) (he1 : e<1/1000) (heps : 0< eps) (hc : 0< c) (hcb : c≤ b) (hA : 0≤ A)
    (hR : 0≤ R) (hdmin : 0< dmin) (hdmax : 0≤ dmax) (hdRange : dmin≤ dmax) (hrmin : 0< rmin)
    (hτ : 0< τ) (hε : 0< ε) (hκ : 0< κ) (hcost : 0≤ cost) (hmesh : 0< mesh)
    (hbudget : 8*e*R+κ≤ ε) (hgap : ε< rmin*mesh) (hmargin : 0< margin)
    (hheight : 2*τ< dmin*cost) (hloss : τ*(2+4*eps)< loss)
    (S : Finset (Ideal O)) (hS : SourceExclusions S) (hfirst : FirstTail (4*e) S)
    (hmax : ∀P∈S,P.IsMaximal)
    (ell : Fin N→ℝ) (hell : Function.Injective ell)
    (hello : ∀j,dmax*rmin≤ ell j) (hellhi : ∀j,ell j≤ dmin*R)
    (W : Fin N→ℝ→ℂ)
    (hWs : ∀j,Function.support (W j)⊆Ioo c b) (hW : ∀j,ContDiff ℝ ∞ (W j)) (hWB : ∀j t,‖W j t‖≤ A)
    (hellsum : ∑j,ell j=(RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)))
    (hsupply : (7/37:ℝ)*dmax≤ (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ))) (hdmax1 : dmax≤1) (hε1 : ε≤1/1000) (hκ1 : κ≤1)
    (hτzero : τ< dmin/2) (hτheight : 4*τ< dmin*cost)
    (hwbudget : 12*e*((22:ℝ)+2)+8*κ+2*cost≤ ε/2)
    (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφp : tsupport φ⊆Ioi 0) (hφ0 : ∀y,0≤ φ y) (hφne : φ≠0)
    (a₀ b₀ B₀ : ℝ) (ha₀ : 0< a₀) (hab₀ : a₀≤ b₀) (hB₀ : 0< B₀)
    (hφs : Function.support φ⊆Ioo a₀ b₀) (hφB : ∀y,φ y≤ B₀)
    (εm ν logCost heightCost momentCost : ℝ)
    (hεm : 0< εm) (hν : 0< ν)
    (hlog : 0< logCost) (hMomentHeight : τ< heightCost)
    (μ saving : ℝ) (hμ : 0≤ μ)
    (hfinal : (159*ε+εm+R+7*ν)+μ+
      (26*e+(N+8)*eps+loss+mesh*(RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)))+
      (logCost+heightCost+momentCost)+saving≤3/4000000000000)
    (W0 W1 : SchwartzMap ℝ ℂ) (a0 b0 a1 b1 : ℝ) (ha0 : 0< a0) (ha1 : 0< a1)
    (hW0 : Function.support W0⊆Icc a0 b0) (hW1 : Function.support W1⊆Icc a1 b1)
    (counts : ProbeFinalAssembly.CountParameters M H εm) :
    ∃C : ℝ,0< C ∧
    ∀η : Character,∀ᶠZ : ℝ in atTop,
      ∀d : ℝ,dmin≤ d → d≤ dmax → ∀(v a C0 : ℝ),0≤ v → v≤ ((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)+(1 / 8000000000000 : ℝ) → d-v≤ μ →
      51/100< a → a≤7/8 → 0≤ C0 → ∀rows : Finset FreeRow,
      (∀u∈rows,u.val≠1 ∧ Z^(1/100:ℝ)≤ rowNorm u ∧
        (calibrationForSet S hmax).residueMonoid u.val≠0 ∧ rowNorm u≤ Z^(d-margin)) →
      (∀u∈rows,Z^v≤ rowNorm u ∧ rowNorm u≤2*Z^v) →
      ∀i : ℕ,i≤ n →
      (∀u∈rows,detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        (3*(i+1:ℕ)*Z^τ)< a+2*e) →
      (∀u∈rows,a≤ detectorMaximum (sourceDetectorFamily S hS.prime η u (rayCubeFamily M H hH u))
        ((3*i:ℕ)*Z^τ)) →
      let Y : Fin N→ℝ := fun j=>Z^(ell j)
      let T : Fin N→Finset ProbePhysical.PrimeIdeal := fun j=>pool (RayQuotient.identityClass M H) S c b (Y j)
      (∀t : HeightSpace,((|t.1.1|≤(3*i+1:ℕ)*Z^τ ∧ |t.2|≤(3*i+1:ℕ)*Z^τ) ∧ |t.1.2|≤(3*i+1:ℕ)*Z^τ) →
      SourceMomentsAt M H hH S hS.prime η rows ell W Z d a ε τ dmax b R mesh i
        ((17/50:ℂ)+t.1.2*Complex.I) 0
        (if 2*a-1≤5/6 then counts.cB else counts.cH) (if 2*a-1≤5/6 then counts.kB else counts.kH)
        (C0*Z^momentCost) (Z^heightCost) εm) →
      ‖finiteCentralCubeRows S hS hmax η rows T (nonfloorPoolOutside M H S N c b Y) W Y
        W0 W1 (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2)) (Z^((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2)) Z e (fun _=>a) (fun _=>(3*i+1:ℕ)*Z^τ)‖≤
        C*C0*(η.modulus.absNorm:ℝ)^(2*eps)*Z^((fun x : ℝ => x + ((1 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) - (192821 / 1562500 : ℝ)) / 2) / 2 - 1 + ((1 + 3 * (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) + (192821 / 1562500 : ℝ)) / 2) / 6) ((11 : ℝ) / 12 - (RH.Transport.Geometry.ell (214651003 / 1250000000000 : ℝ)) / 4)-saving) := by sorry

end

end RH.Transport.PhysicalHigh
