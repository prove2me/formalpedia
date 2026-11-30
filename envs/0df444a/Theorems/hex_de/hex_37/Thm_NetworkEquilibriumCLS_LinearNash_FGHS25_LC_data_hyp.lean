-- Prove2me | Theorems.hex_de.hex_37.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_data_hyp
-- name    : NetworkEquilibriumCLS.LinearNash.FGHS25.LC.data_hyp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:11.68005+00:00
-- url     : https://prove2.me/theorems/de372c78-f9db-59ec-9e49-596186ed32ec
-- title:
--   Data-block gate equations of a slot of the robust mesa circuit
-- statement:
--   Throughout, $C=$ `tlBuild n m Γ B` is the robust truncated-linear mesa circuit of the definition file `NetworkEquilibriumCLS_LinearNash_FGHS25TL`. For a perturbation $\pi:\mathbb N\to\mathbb R$ and input $y\in\mathbb R^2$, $V_v=$ `tv C π y v` is the value of variable $v$ when gate $k$ (variable $k+2$) is evaluated as $T_{[0,1]}(\alpha x_l+\beta x_r+\gamma+\pi_k)$, with $T_{[0,1]}(t)=\max(0,\min(1,t))$ written `clip`. The circuit has four slots $\sigma\in\{0,1,2,3\}$ of length $SL$, slot $\sigma$ starting at variable $2+\sigma\,SL$; $B$ is a well-formed Boolean circuit with $w=B.n\ge1$ input wires and $n\ge1$.
--
--   **Statement (data-block gates).** For every slot $\sigma<4$, input $y$ and coordinate $i<2$, the values $V$ satisfy the data-block gate equations `DataHyp` for block $i$ of slot $\sigma$. The block starts at variable $2+\sigma SL+D_0+i(6m+2)$, its residual input is the variable $2+\sigma SL+iXL+XL-1$, and the output bit $e$ it reads is the wire variable of output `B.outs[(1+2i+(e mod 2))m+⌊e/2⌋]` of the simulated Boolean circuit.
--
--   The data block scales the residual and accumulates the gradient bits with weights $\pm2^{-(\lfloor e/2\rfloor+1)}$. This lemma identifies all of its gates in `tlBuild`.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Computing KKT Solutions of Quadratic Programs, J. ACM 72(5):31 (2025), arXiv:2311.13738, Lemma 5.1 (p.32), construction in Sections 5.1-5.3 (p.34-44). Sub-lemma of the formalized proof of Lemma 5.1 (own decomposition of the construction).

import Mathlib
import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_31.hex_f2.Def_ConstrSOSP_encCircuit
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem data_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (y : Fin 2 → ℝ) (i : ℕ) (hi : i < 2) :
    DataHyp n m (tv (tlBuild n m Γ B) π y) (2 + σ * SL n m B + D0 n B + i * (6 * m + 2))
      (2 + σ * SL n m B + i * XL n + XL n - 1)
      (fun e => 2 + σ * SL n m B + W0 n + B.outs.getD ((1 + 2 * i + e % 2) * m + e / 2) 0) π := by sorry

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC
