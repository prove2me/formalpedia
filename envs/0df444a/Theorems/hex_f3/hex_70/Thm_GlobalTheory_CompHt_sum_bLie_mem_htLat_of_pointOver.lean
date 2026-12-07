-- Prove2me | Theorems.hex_f3.hex_70.Thm_GlobalTheory_CompHt_sum_bLie_mem_htLat_of_pointOver
-- name    : GlobalTheory.CompHt.sum_bLie_mem_htLat_of_pointOver
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:44:54.053344+00:00
-- url     : https://prove2.me/theorems/f37029a5-1172-5e9b-829d-b29bf0a21b24
-- title:
--   Comp Ht: sum b Lie mem ht Lat of point Over
-- statement:
--   The Comp Ht construction uses the sum b Lie mem ht Lat of point Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L174-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumBLieMemHtLatIffOfPointOver.lean#L174-L210

import Mathlib
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_56.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomExtOfGrpPullback
import Definitions.hex_c4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionMap
import Definitions.hex_a4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumBLieMemHtLatIffOfPointOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.EigenSplit GlobalTheory.Frames GlobalTheory.AllWt GlobalTheory.CompHt
open GlobalTheory.KernelNoTorsion
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompHt
open IndepPoint

theorem GlobalTheory.CompHt.sum_bLie_mem_htLat_of_pointOver {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ}
    [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
    [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [Algebra ℤ_[p] O] [Algebra ℤ_[p] C]
    [IsScalarTower ℤ_[p] O C] [Algebra c.F C] [StarRing (𝓞 E)] {T : CDVR} {x₀ : Sp T.Fr ⟶ Xo.X} {k : T.Fr →+* C}
    {kO kO' : T.V →+* O} {P P' : Point p v O (𝓞 E)} {ψ : P.A.A.left ⟶ Xo.univ.t.G.left}
    {ψ' : P'.A.A.left ⟶ Xo.univ.t.G.left} (h : PointOver P x₀ k kO ψ) (h' : PointOver P' x₀ k kO' ψ')
    (τ : E →+* ℂ) {n : ℕ} {u : Fin n → (Sp (DualNumber C) ⟶ Xo.univ.t.G.left)} {x : Fin n → LieG P.Gt}
    {x' : Fin n → LieG P'.Gt} (hx : ∀ j, LieTie P ψ (x j) (u j)) (hx' : ∀ j, LieTie P' ψ' (x' j) (u j))
    (a : Fin n → C) (ha : ∑ j, a j • P.bLie (x j) ∈ htLat c P τ) : ∑ j, a j • P'.bLie (x' j) ∈ htLat c P' τ := by sorry
