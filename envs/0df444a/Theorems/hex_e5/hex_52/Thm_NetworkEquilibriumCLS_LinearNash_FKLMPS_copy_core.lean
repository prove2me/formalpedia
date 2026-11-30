-- Prove2me | Theorems.hex_e5.hex_52.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_copy_core
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.copy_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:04:28.141423+00:00
-- url     : https://prove2.me/theorems/e552e665-5a4b-4ec3-9090-a6640875a8bd
-- title:
--   Copy gadget core (FKLMPS Figure 15, Lemmas 4 and 5)
-- statement:
--   **Copy gadget, core part** (FKLMPS, Appendix C.5, Figure 15; first claims of Lemma 4 and Lemma 5).
--
--   Let $G$ be a vertex-weighted graph and $b$ a local max-cut. The copy gadget for one bit has a vertex $\eta$ (the paper's $\eta_{i,A}$) whose neighbours are exactly, without repetition: a vertex $F$ (the paper's $F_{i,A}$, driven by $Flag$ through a leverage gadget), a constant vertex $z$ on side $o$ with $w_z=w_F$, the bit $Nx$ of the next best neighbour (the paper's $Next_{A,i}$), the vertex $T$ (the paper's $T_{i,A}$), and further vertices $R_\eta$ (the first level of the leverage gadget towards the input $I_{i,B}$). The neighbours of $T$ are exactly $\eta$ and further vertices $R_T$ (in the equality gadget). Assume $w_\eta,w_T>0$ and
--
--   $$w_{Nx}+w_T+\sum_{R_\eta}w<w_F+w_z,\qquad w_T+\sum_{R_\eta}w<w_{Nx},\qquad \sum_{R_T}w<w_\eta .$$
--
--   (With the paper's weights $w_F=w_z=2^{110N}$, $w_{Nx}=2^{100N}$, $w_\eta=2^{40N}$, $w_T=2^{30N}$, leverage bias $\approx2^{75N}$, and $R_T$ of weight $2^{20N}+2^{10N}$.) Then:
--
--   1. if $F$ is on the same side $o$ as the constant $z$, then $\eta=\neg o$ (so the bit $Nx$, joined to $\eta$ and to a constant of the same weight on side $o$, experiences zero bias from the gadget: Lemma 5);
--   2. if $F$ is on side $\neg o$, then $\eta=\neg Nx$ and $T=Nx$ (Lemma 4, first claim: $T=Next$).
--
--   In $Copy_A$ the constant is $0$ ($o$ = `false`) and $F=\neg Flag$, so $Flag=0$ gives $T_A=Next_A$ and $Flag=1$ makes $Next_A$ indifferent; in $Copy_B$ the constant is $1$ and the roles of $Flag$ are exchanged.
--
--   **Formalization Note.** The paper's "slightly more than $2^{75N}$ bias from $I_{i,B}$ due to leveraging" is represented by the neighbour list $R_\eta$ and its total weight.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, Appendix C.5 'The Copy Gadget', Figure 15 (printed p. 44), Lemma 4 (first claim) and Lemma 5 with proofs (printed pp. 44-45).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.copy_core (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (F z Nx T η : Fin G.n) (Rη RT : List (Fin G.n)) (o : Bool)
    (hLη : (F :: z :: Nx :: T :: Rη).Nodup)
    (hNη : ∀ r, symW G.edgeW η r = if r ∈ F :: z :: Nx :: T :: Rη then G.wt η * G.wt r else 0)
    (hLT : (η :: RT).Nodup)
    (hNT : ∀ r, symW G.edgeW T r = if r ∈ η :: RT then G.wt T * G.wt r else 0)
    (hz : b z = o) (pη : 0 < G.wt η) (pT : 0 < G.wt T)
    (wFz : G.wt F = G.wt z) (w1 : G.wt Nx + G.wt T + (Rη.map G.wt).sum < G.wt F + G.wt z)
    (w2 : G.wt T + (Rη.map G.wt).sum < G.wt Nx) (w3 : (RT.map G.wt).sum < G.wt η) :
    (b F = o → b η = !o) ∧ (b F = !o → b η = !b Nx ∧ b T = b Nx) := by sorry
