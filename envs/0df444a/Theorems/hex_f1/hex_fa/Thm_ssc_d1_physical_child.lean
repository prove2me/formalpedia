-- Prove2me | Theorems.hex_f1.hex_fa.Thm_ssc_d1_physical_child
-- name    : ssc_d1_physical_child
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:14.840032+00:00
-- url     : https://prove2.me/theorems/f1fa930e-7d76-55c8-b2d3-90d76488acd8
-- title:
--   Identification with the ordered child network contraction
-- statement:
--   For each affordable or unaffordable exponent tuple, the abstract group value is exactly the contraction whose left vertices are the retained vertices from both old sides and whose right vertices are the packets. Each vertex reads only its ordered incident bits; packet entries are finite coefficient evaluations and source powers.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, child recursion identity. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_57.hex_e5.Def_SscChildNetwork

theorem ssc_d1_physical_child {K R : Type} [Fintype K] [DecidableEq K] [CommRing R] {n a r p l h : ℕ}
    (L : Ssc.D1.TileLayout K n a r) (injective : Function.Injective L.place)
    (W : Fin n → Fin n → R) (Q : Fin n → L.Addresses → ℕ → R)
    (off : ∀ e j, (L.place e).1≠(L.place j).1 → W e j=0)
    (support : ∀ e t, (L.place e).1≠t.1 → ∀ b, Q e t b=0)
    (lv : Fin l → Fin r) (rv : Fin h → Fin r) (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n))
    (left : ∀ v, ∀ e∈lp v, L.rowSide e=lv v) (right : ∀ v, ∀ e∈rp v, L.colSide e=rv v)
    (le : Fin l → List Bool → R) (re : Fin h → List Bool → R) (g : Fin r) (β : Ssc.D1.ModeCode (L.counts p) p) :
    let retained := Ssc.D1.retainedEntry L.rowSide L.colSide lv rv lp rp le re
    let P := Ssc.D1.groupedRows (fun t => (Ssc.D1.portsIn L.rowSide t).card) retained
      (Ssc.D1.groupedRead L.rowSide L.colSide) (L.localTerm W) (L.coefficients (p:=p) Q)
    Ssc.D1.codedChild P (L.sources p) β g=L.childContraction W Q lv rv lp rp left right le re g β := by sorry
