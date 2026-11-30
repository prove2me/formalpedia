-- Prove2me | Theorems.hex_f7.hex_5f.Thm_BddSupp_tendstoLocallyUniformly_gradPotReg
-- name    : BddSupp.tendstoLocallyUniformly_gradPotReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:48.928156+00:00
-- url     : https://prove2.me/theorems/f75fd4b2-ef7e-54a4-99e7-7add9961d572
-- title:
--   Bdd Supp: tendsto Locally Uniformly grad Pot Reg
-- statement:
--   The Bdd Supp construction uses the tendsto Locally Uniformly grad Pot Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5380-L5411
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5380-L5411

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
open BddSupp
variable {f : ℂ → ℝ} {M ρ : ℝ}

theorem BddSupp.tendstoLocallyUniformly_gradPotReg (hf : BddSupp f M ρ) :
    TendstoLocallyUniformly (fun n : ℕ => gradPotReg (1 / (n + 1 : ℝ)) f) (gradPot f) atTop := by sorry
