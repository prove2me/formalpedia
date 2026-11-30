-- Prove2me | Theorems.hex_fd.hex_4b.Thm_SeveralComplexVariables_holomorphicMap_tendsto_iff
-- name    : SeveralComplexVariables.holomorphicMap_tendsto_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:42.974287+00:00
-- url     : https://prove2.me/theorems/fd4b4d18-b44d-49ab-8477-2341ff4fba6c
-- title:
--   Several Complex Variables: holomorphic Map tendsto iff
-- statement:
--   The inherited topology on holomorphic maps is precisely locally uniform convergence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L114-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/FunctionSpace.lean#L114-L118

module
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Definitions.hex_9d.hex_05.Def_SeveralComplexVariables_FunctionSpace
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
variable [CompleteSpace F]
omit [CompleteSpace F]

theorem SeveralComplexVariables.holomorphicMap_tendsto_iff {U : TopologicalSpace.Opens (ι → ℂ)}
    {κ : Type*} {l : Filter κ} {f : κ → HolomorphicMap U F} {g : HolomorphicMap U F} :
    Tendsto f l (𝓝 g) ↔ TendstoLocallyUniformlyOn
      (fun n => openExtension U (f n).val) (openExtension U g.val) l U := by sorry
