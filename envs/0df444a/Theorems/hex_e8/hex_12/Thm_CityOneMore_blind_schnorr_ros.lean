-- Prove2me | Theorems.hex_e8.hex_12.Thm_CityOneMore_blind_schnorr_ros
-- name    : CityOneMore.blind_schnorr_ros
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:21.509702+00:00
-- url     : https://prove2.me/theorems/e8127137-7cb2-5eff-bfd6-e15fcbbe0fb6
-- title:
--   Concurrent forgery of blind Schnorr signatures from the ROS attack
-- statement:
--   Let $G$ be a group of odd prime order $p\le2^\ell$, $g\in G$, secret key $x\in\mathbb Z_p$ and public key $X=g^x$. An honest signer opens $\ell$ concurrent sessions with nonces $r_j$ and commitments $R_j=g^{r_j}$ and answers challenges $c_j$ with $s_j=r_j+c_jx$. For every hash function $H_s:G\times M\to\mathbb Z_p$, every injective message encoding $\mu:\mathbb Z_p^\ell\to M$ and all $x$, $r$, the explicit forger of the definition file (challenges `forgerChal` computed from $R$ by running $\mathrm{rosAttack}$ on $\rho\mapsto H_s(\prod_jR_j^{\rho_j},\mu(\rho))$; forgeries `forgerOut` computed from $R$ and $s$) outputs $\ell+1$ Schnorr signatures $(\tilde R_i,\tilde s_i)$ on pairwise distinct messages, each valid: $g^{\tilde s_i}=\tilde R_i\cdot X^{H_s(\tilde R_i,\mathrm{msg}_i)}$.
-- source:
--   C. P. Schnorr, Security of Blind Discrete Log Signatures against Interactive Attacks, ICICS 2001, https://doi.org/10.1007/3-540-45600-7_1 (a ROS solution yields a one-more forgery for blind Schnorr signatures); F. Benhamouda, T. Lepoint, J. Loss, M. Orrù, M. Raykova, On the (in)security of ROS, EUROCRYPT 2021, https://eprint.iacr.org/2020/945 (the resulting attack with $\ell\ge\log_2p$ concurrent sessions)

import Mathlib
import Definitions.hex_cd.hex_93.Def_CityOneMore

namespace CityOneMore

/-- **Concurrent forgery of blind Schnorr signatures from ROS (Schnorr 2001; BLLOR21;
attack on blind Schnorr).** Let `G` have odd prime order `p ≤ 2 ^ ℓ`, base `g`, secret key `x` and
public key `X = g ^ x`. The signer opens `ℓ` sessions with nonces `r j`, commitments
`R j = g ^ r j`, and answers the challenges `c j` with `s j = r j + c j * x`. For every hash
function `Hs` and every injective message encoding `μ`, the forger `forgerChal` /
`forgerOut` (which sees only `R` and `s`) outputs `ℓ + 1` valid Schnorr signatures on
pairwise distinct messages. -/
theorem blind_schnorr_ros {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
    (p ℓ : ℕ) [Fact p.Prime] (hp : 2 < p) (hℓ : p ≤ 2 ^ ℓ) (hG : Fintype.card G = p)
    {M : Type} (g : G) (x : ZMod p) (r : RVec p ℓ) (Hs : G × M → ZMod p)
    (μ : RVec p ℓ → M) (hμ : Function.Injective μ) :
    let R : Fin ℓ → G := fun j => g ^ (r j).val
    let s : RVec p ℓ := fun j => r j + forgerChal Hs μ R j * x
    Function.Injective (fun i => (forgerOut Hs μ R s i).1) ∧
      ∀ i, schnorrVerify g (g ^ x.val) Hs (forgerOut Hs μ R s i).1
        (forgerOut Hs μ R s i).2 := by
  sorry
end CityOneMore
