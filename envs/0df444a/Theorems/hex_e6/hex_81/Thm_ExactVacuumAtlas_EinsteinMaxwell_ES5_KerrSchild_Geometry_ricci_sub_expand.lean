-- Prove2me | Theorems.hex_e6.hex_81.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_KerrSchild_Geometry_ricci_sub_expand
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geometry.ricci_sub_expand
-- status  : Proved
-- author  : @He Wang
-- created : 2026-11-04T18:00:30.781871+00:00
-- url     : https://prove2.me/theorems/e681c7eb-0d0c-4381-870c-bd4327f6f02d
-- title:
--   Pointwise expansion of the registered ricci difference (genuine pd linearity)
-- statement:
--   Pointwise expansion of the registered `ricci` difference (genuine `pd` linearity).
--
--   **Scope.** Supporting result in the formal proof chain of Atlas VII Unit A: the restricted geodesic Kerr–Schild obstruction on the actual asymptotic branch of the five-dimensional, $\Lambda = 0$, source-free Einstein–Maxwell radial system with two equal-magnitude angular momenta. It asserts exactly the Lean statement of this node for the data stated there; it does not claim the existence of a solution, a horizon or a black hole.
-- source:
--   He Wang, Exact Spacetime Atlas VII, Unit A (restricted Kerr–Schild obstruction on the actual asymptotic branch, VII17). Local source, no public repository; commit f64ba9c823ec; Atlas/EinsteinMaxwell/ES5/KerrSchild/KSRicci.lean#L51-L74; SHA-256 aafee68ecbc6cbecc405990bce4ac1e2aab6836af1a98ba510524447fce6f4ea. Registered definitions: mission/PHYSICS_BOUNDARY.md (Atlas VII sections P–XVII). Physical Kerr–Schild obstruction: Fröb–Khavkine–Málek–Pravda, Eur. Phys. J. C 82 (2022) 215, arXiv:2112.13266 (Eqs. 23–25, 33, 59–60).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
import Definitions.hex_bc.hex_e9.Def_Atlas_EinsteinMaxwell_ES5_Generic_Cert
import Definitions.hex_f9.hex_33.Def_Atlas_EinsteinMaxwell_ES5_Generic_Data
import Definitions.hex_80.hex_79.Def_Atlas_EinsteinMaxwell_ES5_Generic_Reduced
import Definitions.hex_ef.hex_af.Def_Atlas_EinsteinMaxwell_ES5_Generic_Tables
import Definitions.hex_10.hex_c7.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_CoordinateAcceleration
import Definitions.hex_18.hex_d7.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_KSConnection
import Definitions.hex_4c.hex_2f.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_KSMetric
import Definitions.hex_d8.hex_88.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_KSRicci
import Definitions.hex_cb.hex_6e.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_MaxwellFrame
import Definitions.hex_61.hex_f0.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_PaperGauge
import Definitions.hex_38.hex_e2.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVP
import Definitions.hex_cb.hex_5d.Def_Atlas_EinsteinMaxwell_ES5_KerrSchild_RadialBVPEquivalence
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
open scoped ContDiff Topology Matrix
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.NullDirections (contract2)
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geodesic
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild
open ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geometry
variable {Γ Γb : Fin 5 → Fin 5 → Fin 5 → Pt 5 → ℝ} {K : Pt 5 → Fin 5 → ℝ} {U : Set (Pt 5)}
  {x : Pt 5}

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.KerrSchild.Geometry.ricci_sub_expand (hΓ : ∀ a p q, DifferentiableAt ℝ (Γ a p q) x)
    (hΓb : ∀ a p q, DifferentiableAt ℝ (Γb a p q) x) (p q : Fin 5) :
    ricci Γ p q x = ricci Γb p q x + ∑ i, pd i (cdiffOf Γ Γb i p q) x
      - ∑ i, pd q (cdiffOf Γ Γb i p i) x + ∑ i, ∑ j, qTerm Γb (cdiffOf Γ Γb) x p q i j := by sorry
