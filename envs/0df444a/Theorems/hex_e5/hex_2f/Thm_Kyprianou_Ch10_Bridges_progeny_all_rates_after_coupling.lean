-- Prove2me | Theorems.hex_e5.hex_2f.Thm_Kyprianou_Ch10_Bridges_progeny_all_rates_after_coupling
-- name    : Kyprianou.Ch10.Bridges.progeny_all_rates_after_coupling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:48:09.134412+00:00
-- url     : https://prove2.me/theorems/e52f6eb5-db3d-569e-bfe9-30a7e60b2c24
-- title:
--   The full progeny transform follows from the actual Lamperti lifetime law
-- statement:
--   Use the reflected first-passage identity for positive rates and the zero-rate theorem applied to a measurable modification of total progeny.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem Kyprianou.Ch10.Bridges.progeny_all_rates_after_coupling {ΩY ΩX : Type} [MeasurableSpace ΩY] [MeasurableSpace ΩX]
    (Y : CSBPRaw ΩY) (X : Levy.PositiveJumpPaths ΩX) (T : Mechanism.Parameters)
    (hX : Levy.HasLevyLaw X) (hL : HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (x : Time) (hZ : AEMeasurable (Progeny.total Y.process) (Y.law x))
    (hLaw : (Y.law x).map (Progeny.total Y.process) =
      (X.law (x : ℝ)).map (Levy.firstStrictNegative X.path)) :
    ∀ q : Time,
      (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
        Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass)) := by sorry
