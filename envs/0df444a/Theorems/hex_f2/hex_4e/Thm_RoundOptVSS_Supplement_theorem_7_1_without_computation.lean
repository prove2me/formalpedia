-- Prove2me | Theorems.hex_f2.hex_4e.Thm_RoundOptVSS_Supplement_theorem_7_1_without_computation
-- name    : RoundOptVSS.Supplement.theorem_7_1_without_computation
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T13:50:40.627602+00:00
-- url     : https://prove2.me/theorems/f24e3476-a538-5afb-b292-349541304202
-- title:
--   Theorem 7.1 without its computation clause — the §7 protocol is a key-uniform WSS with polynomial communication
-- statement:
--   Theorem 7.1 (p. 24 of Liu-Zhang and Masserova, *Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity*, STOC 2027 submission 1405) says that the protocol of §7.2 with the IC of §5.1 is a key-uniform WSS with three sharing rounds, one reconstruction round, key length $m_{\mathrm{WS}}$, perfect sharing privacy, polynomial communication and computation, and error (7). This statement is that theorem with the computation clause left out.
--
--   There is one polynomial $p$ such that for all finite fields $\mathbb F\subseteq\mathbb E$ and all public constants, at every admissible parameter set with $t<n/2$, against static rushing adversaries corrupting at most $t$ parties, the protocol
--
--   1. is of broadcast-then-decode type (Definition 6.1) with key length $m_{\mathrm{WS}}=6(n-1)(n-2)$;
--   2. is a key-uniform WSS (Definitions 4.1 and 6.2) with perfect sharing privacy and error
--   $$\varepsilon_{\mathrm{WSS}}=Mn\Big(\frac1{q-1}+\frac{\delta}{|\mathcal A|}\Big),\qquad q=|\mathbb F|,\quad\delta=h+t-1,\quad M=(n-1)(t+1)+3(n-1)(n-2);$$
--   3. has polynomial communication: the message cap and every honest state and message have size at most $p(n+h)$.
--
--   **Formalization Note** The scheme is `wssScheme cfg` and the sizes are measured in its layout `wssLayout cfg`, in the cost model of `RoundOptVSS.Supplement.Cost`. The statement `RoundOptVSS.Supplement.theorem_7_1`, which also asks for programs computing the honest maps within a polynomial number of steps in that model, was disproved: the layout writes two kinds of coins identically while the protocol treats them differently, so no program reading the layout can compute the honest maps. The disproof concerns that encoding, not the paper's computation claim, which is simply not addressed here.
-- source:
--   Liu-Zhang, Masserova, Round-Optimal Statistical Verifiable Secret Sharing with Polynomial Complexity, manuscript (STOC 2027 submission 1405), Theorem 7.1 (all clauses except polynomial computation), p. 24, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1405.pdf

import Definitions.hex_46.hex_ed.Def_RoundOptVSS_Model
import Definitions.hex_17.hex_2d.Def_RoundOptVSS_Supplement_Cost
import Definitions.hex_7c.hex_db.Def_RoundOptVSS_Supplement_KeyUniform
import Definitions.hex_5c.hex_eb.Def_RoundOptVSS_Supplement_WSSProtocol

open scoped ENNReal

namespace RoundOptVSS.Supplement

theorem theorem_7_1_without_computation :
    ∃ p : Polynomial ℕ,
      ∀ (𝔽 𝔼 : Type) [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Fintype 𝔼] [Algebra 𝔽 𝔼]
        (cfg : (P : Params) → WSSCfg 𝔽 P),
        IsBTDOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) ∧
        (∀ P : Params, (wssScheme (𝔼 := 𝔼) cfg).ℓ P = mWS P.n) ∧
        IsKeyUniformWSSOn (CfgAdm cfg) (wssScheme (𝔼 := 𝔼) cfg) (epsWSS cfg) ∧
        Communication (CfgAdm cfg) (wssLayout (𝔼 := 𝔼) cfg) (wssScheme (𝔼 := 𝔼) cfg).prot
          (fun P => P.n + P.h) p := by sorry

end RoundOptVSS.Supplement
