-- Prove2me | Theorems.hex_e2.hex_54.Thm_SquareMaximality_Dual_twoForestResistance_eq_inv_reducedLaplacian
-- name    : SquareMaximality.Dual.twoForestResistance_eq_inv_reducedLaplacian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:38.156272+00:00
-- url     : https://prove2.me/theorems/e2547744-fbdf-5f12-927a-f1d2bc8325a2
-- title:
--   Dual: two Forest Resistance eq inv reduced Laplacian
-- statement:
--   The Dual construction uses the two Forest Resistance eq inv reduced Laplacian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L630-L658
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L630-L658

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.twoForestResistance_eq_inv_reducedLaplacian
    (hCofactor : TwoForestCofactorInput)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (a b : V) (hab : a ≠ b)
    (hnotadj : ¬G.Adj a b) :
    twoForestResistance G a b =
      (rayleighReducedLaplacian G b)⁻¹ ⟨a, hab⟩ ⟨a, hab⟩ := by sorry
