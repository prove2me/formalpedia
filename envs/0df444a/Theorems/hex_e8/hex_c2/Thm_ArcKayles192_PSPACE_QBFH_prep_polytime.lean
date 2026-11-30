-- Prove2me | Theorems.hex_e8.hex_c2.Thm_ArcKayles192_PSPACE_QBFH_prep_polytime
-- name    : ArcKayles192.PSPACE.QBFH.prep_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:57.555745+00:00
-- url     : https://prove2.me/theorems/e8c26bd2-0734-4da4-8e90-0cc4b1dfd8b4
-- title:
--   Preparing the QBF writer input is polynomial-time
-- statement:
--   **Preparing the writer's input is polynomial-time.** Let $M$ be a `FinTM2`, $\iota$ an input-alphabet map, $o$ an output symbol, $p\in\mathbb N[X]$ and $F$ a polynomial-time map. Write $P=p(|w|)$ and $N=\mathrm{encLen}(M,P)$. Then there is a polynomial-time computable $\mathrm{prep}$ with
--
--   $$\mathrm{prep}(w)=\big\langle 1^N,\big\langle 1^N,\big\langle F(\langle 1^P,1^N,1^N\rangle),\ \langle \mathrm{encCfg}(M,P,\mathrm{init}(\iota(w))),\ \mathrm{encCfg}(M,P,\mathrm{halt}([o]))\rangle\big\rangle\big\rangle\big\rangle$$
--
--   for every word $w$.
-- source:
--   Standard Savitch / Stockmeyer–Meyer reduction from polynomial space to QBF; used for the PSPACE-hardness of Pos CNF cited in Bonnet, Arc Kayles is PSPACE-complete (STOC 2027 #192), §2.2 p.4 ([13] Schaefer 1978)

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH

namespace ArcKayles192.PSPACE.QBFH
open Turing AMRangeAvoid.Characterization

theorem prep_polytime (M : FinTM2) (inv : Bool → M.Γ M.k₀) (o : M.Γ M.k₁) (p : Polynomial ℕ)
    (F : Bits → Bits) (hF : PolyTime F) :
    ∃ prep : Bits → Bits, PolyTime prep ∧ ∀ w : Bits,
      prep w = tupleCode [List.replicate (encLen M (p.eval w.length)) true,
        tupleCode [List.replicate (encLen M (p.eval w.length)) true,
          tupleCode [F (tupleCode [List.replicate (p.eval w.length) true,
              List.replicate (encLen M (p.eval w.length)) true,
              List.replicate (encLen M (p.eval w.length)) true]),
            tupleCode [encCfg M (p.eval w.length) (initList M (w.map inv)),
              encCfg M (p.eval w.length) (haltList M [o])]]]] := by sorry

end ArcKayles192.PSPACE.QBFH
