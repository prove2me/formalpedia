-- Prove2me | Theorems.hex_df.hex_26.Thm_ssc_d1_explicit_entry
-- name    : ssc_d1_explicit_entry
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:15.387904+00:00
-- url     : https://prove2.me/theorems/df265e74-2282-5bf4-a44d-32b1090337d3
-- title:
--   Computing every crossing entry of the packed matrix
-- statement:
--   For every real row and every crossing column, evaluating the explicit finite-ring table gives the original packed matrix entry. The common diagonal kernel value is the only externally supplied grid weight.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, explicit row coefficient table. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_08.hex_f2.Def_SscExplicitRows

theorem ssc_d1_explicit_entry {X R K : Type} [CommRing R] [DecidableEq K] {n a r : ℕ} (L : Ssc.D1.TileLayout K n a r)
    (inj : Function.Injective L.place) (hom : Ssc.D1.dyadicIntegers →+* R)
    (ops : Ssc.D1.RingCode X) (read : X → R) (ok : ops.Correct read)
    (integer : ℤ → X) (cast : ∀ k : ℤ, read (integer k)=(k:R)) (p : ℕ) (prec : (2:R)^p=0)
    (shift : Ssc.D1.Grid a) (active : shift≠0) (level : Ssc.D1.gridLevel shift=L.coord.val) (z diagonal : X)
    (onDiag : read diagonal=(Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift
      (some (Ssc.D1.packetCenter a+shift))).eval₂ hom (read z))
    (e j : Fin n) (cross : L.rowSide e≠L.colSide j) :
    let t := Ssc.D1.tileAt L.place L.coord.val j
    Ssc.D1.portWeight hom L.place shift (read z) e j =
      (Finset.range p).sum (fun b => ((2:R)^(b+1)*read (L.explicitTable ops integer shift p z diagonal e t b))*
        (((L.place j).2.val/2^(L.coord.val+1):ℕ):R)^b) := by sorry
