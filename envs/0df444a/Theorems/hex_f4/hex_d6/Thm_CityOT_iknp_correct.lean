-- Prove2me | Theorems.hex_f4.hex_d6.Thm_CityOT_iknp_correct
-- name    : CityOT.iknp_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:25:04.243726+00:00
-- url     : https://prove2.me/theorems/f4d61913-5fb2-54aa-a054-5e0cae518dbd
-- title:
--   IKNP OT extension is correct
-- statement:
--   The sender holds $m$ pairs $x_{j,0},x_{j,1}\in\{0,1\}^\ell$ and the receiver holds $r\in\{0,1\}^m$. The receiver picks an $m\times k$ bit matrix $T$ with rows $t_j$; the sender picks $s\in\{0,1\}^k$. Through $k$ ideal base OTs (roles reversed) the sender learns rows $q_j=t_j\oplus r_j s$ and sends $y_{j,b}=x_{j,b}\oplus H(j,q_j\oplus b s)$; the receiver outputs $z_j=y_{j,r_j}\oplus H(j,t_j)$.
--
--   For every function $H$, all inputs and all $T,s$: $z_j=x_{j,r_j}$ for every $j$.
-- source:
--   Ishai–Kilian–Nissim–Petrank, Extending Oblivious Transfers Efficiently, CRYPTO 2003, https://doi.org/10.1007/978-3-540-45146-4_9, Fig. 1 and Theorem 1 (semi-honest)

import Definitions.hex_6d.hex_b6.Def_CityOT

namespace CityOT

/-- **IKNP correctness.** For every hash `H`, inputs `x`, `r` and coins `T`, `s`, the receiver
outputs `x j r_j` in every position `j`. -/
theorem iknp_correct {k m ℓ : ℕ} (H : Fin m → Bits k → Bits ℓ) (x : Fin m → Bool → Bits ℓ)
    (r : Fin m → Bool) (T : Fin m → Bits k) (s : Bits k) :
    iknpOut H x r T s = fun j => x j (r j) := by sorry

end CityOT
