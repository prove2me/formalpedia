-- Prove2me | Theorems.hex_e5.hex_64.Thm_SeveralComplexVariables_equicontinuous_of_holomorphic_bounded_on_compacts
-- name    : SeveralComplexVariables.equicontinuous_of_holomorphic_bounded_on_compacts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:20:20.011726+00:00
-- url     : https://prove2.me/theorems/e56444a7-d85e-43cc-a8af-84d4834f6930
-- title:
--   Several Complex Variables: equicontinuous of holomorphic bounded on compacts
-- statement:
--   Compact-local bounds on a holomorphic family give equicontinuity. Banach targets
--   are allowed here; finite dimensionality is needed only for compactness in Montel's theorem.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Montel.lean#L33-L68
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Montel.lean#L33-L68

module
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.UniformSpace.Ascoli
public import Definitions.hex_51.hex_de.Def_SeveralComplexVariables_Montel
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function Metric Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
omit [CompleteSpace F]

theorem SeveralComplexVariables.equicontinuous_of_holomorphic_bounded_on_compacts
    {U : TopologicalSpace.Opens (ι → ℂ)} {S : Set (HolomorphicMap U F)}
    (hb : ∀ K ⊆ (U : Set (ι → ℂ)), IsCompact K → ∃ M : ℝ,
      ∀ f ∈ S, ∀ z ∈ K, ‖openExtension U f.val z‖ ≤ M) :
    Equicontinuous (fun f : S => (f.val.val : U → F)) := by sorry
