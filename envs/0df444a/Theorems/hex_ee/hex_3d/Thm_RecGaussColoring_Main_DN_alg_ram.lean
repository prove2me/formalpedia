-- Prove2me | Theorems.hex_ee.hex_3d.Thm_RecGaussColoring_Main_DN_alg_ram
-- name    : RecGaussColoring.Main.DN.alg_ram
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:02:47.205362+00:00
-- url     : https://prove2.me/theorems/ee3d8720-648e-577c-ab3a-daedcadcf8a5
-- title:
--   The dense-progress algorithm runs in polynomial time on the integer RAM
-- statement:
--   Throughout, $\mathrm{alg}_P$ and its subroutines are the algorithm of the definition file `Def_RecGaussColoring_Main_DN_Alg` (KTY24, Algorithms 1–4, with Blum's subroutines and integer thresholds); $kk=\lfloor n^{a_{\mathrm{out}}/Q}\rfloor$ is the progress target and $\Psi=\lfloor n^{a_\Psi/Q}\rfloor$ Blum's parameter.
--
--   For every fixed parameter vector $P$ there is a deterministic CongruencyTU integer-RAM program which, on the encoding of any graph $G$ on $n$ vertices (the number $n$ followed by the row-major adjacency matrix), halts within $p(n)$ steps with all register bit lengths bounded by a fixed polynomial, and outputs exactly $\mathrm{alg}_P(G)$:
--   $$\mathrm{DetSolves}\big(\mathrm{encGraph},\ n,\ \mathrm{True},\ (G,\mathrm{out})\mapsto \mathrm{out}=\mathrm{alg}_P(G)\big).$$
--
--   This is the complexity half of KTY24 Theorem 1: every loop of the algorithm has a polynomial number of iterations (fuels $n+1$, $2n+2$, $|T|+1$, $O(mn)$ degree bins, $4n+4$ regularization buckets, $R$ rounds) and all rational thresholds have polynomially many bits.
-- source:
--   Engineering step (not in the sources): RAM implementation of the algorithm of Kawarabayashi–Thorup–Yoneda, Better coloring of 3-colorable graphs, arXiv:2406.00357 (2024), Algorithms 1–4

import Definitions.hex_b0.hex_23.Def_RecGaussColoring_Main_DN_Alg

open scoped Classical
noncomputable section

namespace RecGaussColoring.Main.DN

open RecGaussColoring.Main

theorem alg_ram (P : Prm) :
    CongruencyTU.DetSolves encGraph graphSize (fun _ => True) (fun I out => out = alg P I) := by sorry

end RecGaussColoring.Main.DN
