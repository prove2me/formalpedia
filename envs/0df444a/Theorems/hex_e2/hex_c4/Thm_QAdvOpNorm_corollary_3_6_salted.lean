-- Prove2me | Theorems.hex_e2.hex_c4.Thm_QAdvOpNorm_corollary_3_6_salted
-- name    : QAdvOpNorm.corollary_3_6_salted
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:57.711009+00:00
-- url     : https://prove2.me/theorems/e2c41e70-1c41-5d69-8e3a-0de1fda96f0d
-- title:
--   Corollary 3.6 for the salted database hierarchy (Section 4.1): Adv^QAI_{G_S}(S, T) ≤ √2 sup_A ‖Π^(K)_{≤P} M_{E(K)_A} Π^(K)_{≤P}‖_op
-- statement:
--   For the salted game $G_S$ with $K\ge1$ salts (base game in the QROM or QRPM) and integers $S,T\ge0$, with $P:=2S(T_{\mathrm{Sample}}+T+T_{\mathrm{Verify}})$ (the base game's query counts):
--   $$\mathrm{Adv}^{QAI}_{G_S}(S,T)\le\sqrt2\sup_A\|\Pi^{(K)}_{\le P}M_{E(K)_A}\Pi^{(K)}_{\le P}\|_{op},$$
--   the supremum over salted online algorithms making at most $T$ queries through Query$_S$ and their input registers, $M_{E(K)}=\frac1K\sum_sM_{E_s}$.
--
--   Differences from the source:
--   - encoding: oracle queries of Sample, Query, Verify, the online and offline algorithms (standard or phase form) → phase-oracle queries |z⟩ ↦ ω_m^{u H(x)}|z⟩ whose query (x, u) is read off the basis state by a label map; an oracle value is written into a register by a phase query on a Fourier-prepared register followed by the inverse QFT; reason: the paper works with phase oracles throughout (p. 10, "From now on, O denotes the phase-oracle query", Lemma 2.1); a label-map query is one query (compute the labels, query, uncompute); same experiments
--   - encoding: a game G = (Sample, Query, Verify) run on registers initialized to |0⟩ with randomness and measurements purified (pp. 13, 15) → Game: challenger register C and public register Pub (challenge, answer, Query registers) started in a unit vector init (purified coins), Sample and Verify circuits with exactly T_Sample and T_Verify queries, one Query call = one query (response label 0 for a call that makes no query), the verification bit V as a predicate win of the final basis state; G.WF = unit init and unitary circuits; reason: the purified form of the paper's operational game (p. 15); the predicate is the bit Verify writes to V, Π = |1⟩⟨1|_V
--   - reading: an online algorithm making at most T queries through Query^H → OnlineAlg: t ≤ T Query calls interleaved with unitaries on Pub ⊗ A ⊗ W (any finite workspace W), each call optionally controlled on a classical predicate of A ⊗ W; reason: Lemma 4.3 (p. 21) simulates a salted call by "at most one controlled query to Query^{H_s}", so the paper's base-game adversaries include controlled calls; for the concrete games (Query = phase oracle, and Yao's box) a controlled call is a call with response label 0 on the off branch
--   - encoding: δ/ε^QAI and δ/ε^BF as suprema of Pr[A wins] or |Pr[A wins] − 1/2| over adversaries (p. 14) → advQAI / advBF: sSup of advOf kind (winning probability computed by running the purified experiment) over well-formed adversaries; S-qubit advice = density matrices ρ_H on (ℂ²)^{⊗S}; BF: any finite A, Z, flag B = Bool, at most P offline queries, postselection on B = 0 with positive probability; reason: the sets are nonempty (an adversary with no queries exists) and bounded by 1, so sSup is the supremum; the winning probability is defined by the experiment, not through E^H
--   - encoding: G_S (Definition 4.1): s ← [K], Sample^{H_s}, Query_S((s,t),(s′,x)) = Query^{H_s}(t,x) if s′ = s else H_{s′}(x), Verify^{H_s} → saltedGame G K: salt s in C (amplitude K^{−1/2}), copied into the public challenge and the adversary's query-salt register s′; a Query_S call runs the base call on H_s if s′ = s, otherwise one query of H_{s′} on a direct query register (x, u) of Pub; reason: for a general base game the Query^{H_s} registers live in the base public register; the separate direct register carries the H_{s′}(x) queries; the adversary can swap registers, so the experiments are the same
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, Corollary 3.6 for the salted database hierarchy (Section 4.1), p. 20

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace QAdvOpNorm

/-- Corollary 3.6 for the salted database hierarchy (arXiv:2609.37467v1, §4.1, p. 20). For the
salted game `G_S` with `K ≥ 1` salts (base game in the QROM or QRPM) and integers `S, T ≥ 0`, with
`P := 2S(T_Sample + T + T_Verify)`:
`Adv^QAI_{G_S}(S, T) ≤ √2 sup_A ‖Π^(K)_{≤P} M_{E(K)_A} Π^(K)_{≤P}‖_op`, the supremum over salted
online algorithms making at most `T` queries through `Query_S` and their input registers. -/
theorem corollary_3_6_salted (Ω : BaseModel) (G : Game Ω.space) (hG : G.WF) (K : ℕ)
    (hK : 0 < K) (S T : ℕ) :
    advQAI (saltedGame G K hK) S T ≤
      Real.sqrt 2 * saltedOpSup Ω G K hK (2 * S * (G.TS + T + G.TV)) T := by sorry

end QAdvOpNorm
