-- Prove2me | Theorems.hex_e0.hex_10.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_Geodesic_ricci_null_field_wedge
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geodesic.ricci_null_field_wedge
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-04T18:00:28.609949+00:00
-- url     : https://prove2.me/theorems/e010c227-465b-4bfe-ac19-c8761bb93772
-- title:
--   Common-momentum wedge
-- statement:
--   **Common-momentum wedge** for an arbitrary actual field (no pregeodesic premise yet): with
--   `ρ = f V⁰/e`, `A = g·accel V` (actual), at every `x ∈ U`:
--   `p' (A₃ + A₄) - a' A₀ = ρ V¹ G`, and `ρ(x) ≠ 0`, `V¹(x) ≠ 0`. Derivatives of `ρ` cancel.
--
--   **Scope.** Supporting result in the formal proof chain of Atlas VII Unit A: the restricted geodesic Kerr–Schild obstruction on the actual asymptotic branch of the five-dimensional, $\Lambda = 0$, source-free Einstein–Maxwell radial system with two equal-magnitude angular momenta. It asserts exactly the Lean statement of this node for the data stated there; it does not claim the existence of a solution, a horizon or a black hole.
-- source:
--   He Wang, Exact Spacetime Atlas VII, Unit A (restricted Kerr–Schild obstruction on the actual asymptotic branch, VII17). Local source, no public repository; commit f64ba9c823ec; Atlas/EinsteinMaxwell/ES5/KerrSchild/GeodesicCongruenceObstruction.lean#L130-L215; SHA-256 40c3447b42aa46d0a5a728dada1ccd4d602bdb3f202b0c97df6a35ba79c094e7. Registered definitions: mission/PHYSICS_BOUNDARY.md (Atlas VII sections P–XVII). Physical Kerr–Schild obstruction: Fröb–Khavkine–Málek–Pravda, Eur. Phys. J. C 82 (2022) 215, arXiv:2112.13266 (Eqs. 23–25, 33, 59–60).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_bc.hex_e9.Def_Atlas_EinsteinMaxwell_ES5_Generic_Cert
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_80.hex_79.Def_Atlas_EinsteinMaxwell_ES5_Generic_Reduced
import Definitions.hex_ef.hex_af.Def_Atlas_EinsteinMaxwell_ES5_Generic_Tables
import Definitions.hex_ec.hex_b6.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_ChargedTail
import Definitions.hex_61.hex_4b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CompactifiedBridge
import Definitions.hex_a9.hex_c8.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CompactifiedResiduals
import Definitions.hex_10.hex_c7.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CoordinateAcceleration
import Definitions.hex_48.hex_44.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_FiniteJetObstruction
import Definitions.hex_5d.hex_4a.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_FiniteTaylorJet
import Definitions.hex_6f.hex_fa.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_GeodesicCongruenceObstruction
import Definitions.hex_4e.hex_7b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_JetRecursion
import Definitions.hex_cb.hex_6e.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_MaxwellFrame
import Definitions.hex_7f.hex_e5.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_OneSidedExtraction
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_cf.hex_5b.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PolynomialJet
import Definitions.hex_ef.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PrincipalGeodesic
import Definitions.hex_38.hex_e2.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVP
import Definitions.hex_cb.hex_5d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVPEquivalence
import Definitions.hex_84.hex_eb.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RicciNullDirections
import Definitions.hex_30.hex_4d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_ScalarCertificate
import Definitions.hex_e1.hex_0d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_SmoothBranch
open scoped ContDiff Topology Matrix
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Radial
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Compact
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.SmoothExt
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.NullDirections
open ExactVacuumAtlas.EinsteinMaxwell.D (einsteinMaxwellD EMCertificateD)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geodesic
variable {I : Set ℝ} {f m N w p a : ℝ → ℝ}

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geodesic.ricci_null_field_wedge (hP : PaperData I f m N w p a) {U : Set (Pt 5)} (hU : IsOpen U)
    (hUI : U ⊆ esDomain I)
    (hpos : ∀ y ∈ U, 0 < f (y 1) ∧ 0 < m (y 1) ∧ 0 < N (y 1) ∧ 0 < alphaSq f m N w p a (y 1))
    (hEin : ∀ y ∈ U, ∀ i j, einsteinMaxwellD (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w)
      (esInverse f (Dfun f m N) (Afun f m) (Hfun m N) w) (esFaraday p a) i j y = 0)
    {V : Pt 5 → Fin 5 → ℝ} (hV : ∀ i, ContDiffOn ℝ 1 (fun y => V y i) U)
    (hNZ : ∀ y ∈ U, V y ≠ 0)
    (hnull : ∀ y ∈ U, contract2 (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w) y (V y) = 0)
    (hRic : ∀ y ∈ U, contract2 (ricciOf (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w)
      (esInverse f (Dfun f m N) (Afun f m) (Hfun m N) w)) y (V y) = 0)
    {x : Pt 5} (hx : x ∈ U) :
    f (x 1) * V x 0 / eFun w p a (x 1) ≠ 0 ∧ V x 1 ≠ 0 ∧
      deriv p (x 1) *
          ((metricMatrix (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w) x *ᵥ
              accel (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w)
                (esInverse f (Dfun f m N) (Afun f m) (Hfun m N) w) V x) 3 +
            (metricMatrix (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w) x *ᵥ
              accel (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w)
                (esInverse f (Dfun f m N) (Afun f m) (Hfun m N) w) V x) 4) -
        deriv a (x 1) *
          (metricMatrix (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w) x *ᵥ
            accel (esMetric f (Dfun f m N) (Afun f m) (Hfun m N) w)
              (esInverse f (Dfun f m N) (Afun f m) (Hfun m N) w) V x) 0 =
      f (x 1) * V x 0 / eFun w p a (x 1) * V x 1 * Gfun p a (x 1) := by sorry
