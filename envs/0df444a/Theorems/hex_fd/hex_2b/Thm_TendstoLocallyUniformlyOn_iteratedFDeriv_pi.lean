-- Prove2me | Theorems.hex_fd.hex_2b.Thm_TendstoLocallyUniformlyOn_iteratedFDeriv_pi
-- name    : TendstoLocallyUniformlyOn.iteratedFDeriv_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:19:12.598514+00:00
-- url     : https://prove2.me/theorems/fd2be3bc-8af0-5f4f-b79f-8e1c9bff2465
-- title:
--   Tendsto Locally Uniformly On: iterated FDeriv pi
-- statement:
--   All iterated Fréchet derivatives converge locally uniformly in multilinear operator norm.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L175-L189
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/LocallyUniform.lean#L175-L189

module
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
set_option autoImplicit true
@[expose] public section
public section
open Filter Set
open scoped Classical
variable {ι κ F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem TendstoLocallyUniformlyOn.iteratedFDeriv_pi
    {U : Set (ι → ℂ)} {l : Filter κ} [l.NeBot]
    {f : κ → (ι → ℂ) → F} {g : (ι → ℂ) → F}
    (hlim : TendstoLocallyUniformlyOn f g l U)
    (hf : ∀ᶠ n in l, AnalyticOnNhd ℂ (f n) U) (hU : IsOpen U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℂ k (f n))
      (iteratedFDeriv ℂ k g) l U := by sorry
