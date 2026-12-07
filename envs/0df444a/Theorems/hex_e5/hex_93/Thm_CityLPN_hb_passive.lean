-- Prove2me | Theorems.hex_e5.hex_93.Thm_CityLPN_hb_passive
-- name    : CityLPN.hb_passive
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:54.105694+00:00
-- url     : https://prove2.me/theorems/e59365e4-01e1-5831-bef2-cb8cb1ab4d64
-- title:
--   Passive security of the HB protocol from decisional LPN
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. In the HB protocol the reader and the tag share a key $s \in \mathbb{F}_2^\kappa$; over rounds $r \in \rho$ the reader sends the rows of a uniform challenge matrix $C \in \mathbb{F}_2^{\rho\times\kappa}$, the tag answers $z = Cs + \nu$ with $\nu$ i.i.d. noise, and the reader accepts iff $\mathrm{wt}(z - Cs) \le t$ (Hamming weight). $\mathrm{Bin}(k,\tau)$ denotes a binomial variable, $\Pr[\mathrm{Bin}(k,\tau) > t] = \sum_{t < w \le k}\binom{k}{w}\tau^w(1-\tau)^{k-w}$. A passive adversary $\mathcal{A}$ (an arbitrary function with a finite coin set) sees $|Q|$ honest transcripts $(C_i, C_i s + \nu_i)$ under a uniform key $s$, then a fresh uniform challenge matrix $C^\ast$, and outputs $z$; it wins if $\mathrm{wt}(z - C^\ast s) \le t$, and $\mathsf{hbWin}_{N,t}(\mathcal{A})$ is its winning probability. $\mathsf{advLPN}_N(D) = |\Pr[D(M, Ms + e) = 1] - \Pr[D(M, u) = 1]|$ is the decisional LPN advantage ($M$, $s$, $u$ uniform, $e$ i.i.d. noise). The reduction $\mathsf{hbRed}(\mathcal{A}, u)$ is the distinguisher on $(|Q| + 1)|\rho|$ samples that uses the blocks $i \in Q$ of its challenge as the transcripts and the last block $(C^\ast, \bar y)$ as the fresh challenge and reference labels, and outputs $1$ iff $\mathrm{wt}(z - \bar y) \le u$. For every $\mathcal{A}$, threshold $t$ and slack $t'$, $$\mathsf{hbWin}_{N,t}(\mathcal{A}) \le \mathsf{advLPN}_N(\mathsf{hbRed}(\mathcal{A}, t + t')) + 2^{-|\rho|}\sum_{i=0}^{t+t'}\binom{|\rho|}{i} + \Pr[\mathrm{Bin}(|\rho|,\tau) > t'].$$ The reduction is to decisional LPN; the further step to search LPN in Katz–Shin is not part of the statement.
-- source:
--   J. Katz, J. S. Shin, Parallel and concurrent security of the HB and HB+ protocols, EUROCRYPT 2006, https://eprint.iacr.org/2005/461; A. Juels, S. Weis, Authenticating pervasive devices with human protocols, CRYPTO 2005, https://doi.org/10.1007/11535218_18; N. Hopper, M. Blum, Secure human identification protocols, ASIACRYPT 2001, https://doi.org/10.1007/3-540-45682-1_4 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **Passive security of HB** (cf. Katz–Shin 2006; fixed reduction). For every passive
adversary `A` seeing `Q` transcripts of `|ρ|` rounds, every acceptance threshold `t` and every
slack `t'`, the success probability is at most the LPN advantage of the fixed reduction
`hbRed A (t + t')` (on `(|Q| + 1) |ρ|` samples), plus the probability
`2^(-|ρ|) Σ_{i ≤ t + t'} C(|ρ|, i)` that a uniform string is within distance `t + t'` of a
fixed one, plus the tail `Pr[Bin(|ρ|, τ) > t']`. -/
theorem hb_passive (N : Noise) {Q ρ κ : Type} [Fintype Q] [Fintype ρ] [Fintype κ]
    [DecidableEq Q] [DecidableEq ρ] [DecidableEq κ] (A : HBAdv Q ρ κ) (t t' : ℕ) :
    hbWin N t A ≤ advLPN N (hbRed A (t + t')) +
      (1 / 2 : ℝ) ^ Fintype.card ρ *
        ∑ i ∈ Finset.range (t + t' + 1), ((Fintype.card ρ).choose i : ℝ) +
      binTail (Fintype.card ρ) N.rate t' := by sorry

end CityLPN
