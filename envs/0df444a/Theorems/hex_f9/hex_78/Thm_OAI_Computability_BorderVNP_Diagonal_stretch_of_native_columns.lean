-- Prove2me | Theorems.hex_f9.hex_78.Thm_OAI_Computability_BorderVNP_Diagonal_stretch_of_native_columns
-- name    : OAI.Computability.BorderVNP.Diagonal.stretch_of_native_columns
-- status  : Proved
-- author  : @plainreed
-- created : 2026-12-08T15:43:28.264386+00:00
-- url     : https://prove2.me/theorems/f9781ef5-5f50-5737-b24c-abc91c0e157b
-- title:
--   A native column realization implies a stretched exponential border-size bound
-- statement:
--   Fix fields $K$ and $F$ of the same characteristic $q$, a paid crossing identity over $K$, a finite family of auxiliary scalars and a stretch schedule $S$. Suppose that every admissible reader of polynomial charge can be realized by the schedule's native columns at all sufficiently large lengths. Then, eventually,
--   $$2^{n^{S.\sigma}} \le \operatorname{borderSize}_F(n,P_n^*).$$
--   Here $P_n^*$ is the integer signed path-count polynomial mapped to $F$. The positive exponent comes from the schedule and is independent of the choice of $F$ in this characteristic.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/DiagonalStretchAssembly.lean#L71-L99

import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433

namespace OAI.Computability.BorderVNP.Diagonal
open Crossing Filter MvPolynomial
universe u v

theorem stretch_of_native_columns
    {K : Type u} [Field K] {D m : ℕ} {ι : Type} [Fintype ι]
    (q : ℕ) [CharP K q] (G : PaidIdentity K D m) (aux : ι → K)
    (S : StretchSchedule) (run : NativeColumns q G aux S)
    (F : Type v) [Field F] [CharP F q] :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ S.σ) ≤
       (borderSize n (map (Int.castRingHom F) (Pstar n)) : ℝ) := by sorry

end OAI.Computability.BorderVNP.Diagonal
