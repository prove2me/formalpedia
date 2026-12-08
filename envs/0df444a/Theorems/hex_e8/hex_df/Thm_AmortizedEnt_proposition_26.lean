-- Prove2me | Theorems.hex_e8.hex_df.Thm_AmortizedEnt_proposition_26
-- name    : AmortizedEnt.proposition_26
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:11.613484+00:00
-- url     : https://prove2.me/theorems/e8dfda8f-a789-5d58-8e43-e11715796a9e
-- title:
--   Proposition 26 — twirling $\mathcal N_G$ by generalized teleportation over the Choi state of $\mathcal N$
-- statement:
--   Let $G$ be a finite group with unitary representations $g\mapsto U^g$ on $A$, forming a one-design, and $g\mapsto V^g$ on $B$, and let $\mathcal N:A\to B$ be a channel with Choi state $\omega_{AB}=\mathcal N_{A''\to B}(\Phi_{AA''})$. Then the operators $E^g_{A'A}=\frac{|A|^2}{|G|}(U^g_{A'})^\dagger\Phi_{A'A}U^g_{A'}$ form a POVM (each is positive semidefinite and $\sum_gE^g=I$), and for every state $\rho$,
--   $$\sum_gV^{g\dagger}_B\operatorname{Tr}_{AA'}\{E^g_{A'A}(\rho_{A'}\otimes\omega_{AB})\}V^g_B=\frac1{|G|}\sum_gV^{g\dagger}_B\mathcal N_{A\to B}(U^g\rho U^{g\dagger})V^g_B=\mathcal N_G(\rho).$$
--
--   Differences from the source:
--   - encoding: finite-dimensional systems of nonzero dimension; quantum channels (CPTP maps) → finite nonempty index types; channels as finite normalized Kraus families (published WildeQIT.QChannel); reason: the same objects in finite dimension; Nonempty only excludes zero-dimensional spaces, which the paper never uses
--   - reading: (B.2) writes the input as ρ_{A'} on the left and U^g_{A'}ρ_A U^{g†}_{A'} on the right → one input state ρ, on A' (≅ A) on the left and as the channel input on the right; reason: notation slip: the proof (B.6)–(B.16) uses one state
--   - reading: "by means of ... the POVM elements as {E^g_{A'A}}" (B.1) → the conclusion includes that each E^g is PSD and Σ_g E^g = I; reason: the proposition presents {E^g} as POVM elements; the proof establishes it (p. 30)
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, Proposition 26, p. 29 (PDF p. 29)

import Mathlib
import Definitions.hex_27.hex_0c.Def_AmortizedEnt_Twirl

open Matrix
open scoped Kronecker ComplexOrder

namespace AmortizedEnt

/-- **Proposition 26** (arXiv:1707.07721v3, p. 29, Eqs. (B.1)–(B.2)). Let `G` be a finite group with
unitary representations `U` on `A` forming a one-design and `V` on `B`, and `N : A → B` a channel
with Choi state `ω_{AB} = N_{A''→B}(Φ_{AA''})`. Then `{E^g_{A'A} = (|A|²/|G|)(U^g_{A'})†Φ_{A'A}U^g_{A'}}_g`
is a POVM, and for every state `ρ`,
`∑_g V^{g†} Tr_{AA'}{E^g_{A'A}(ρ_{A'} ⊗ ω_{AB})} V^g = (1/|G|) ∑_g V^{g†} N(U^g ρ U^{g†}) V^g = N_G(ρ)`. -/
theorem proposition_26 {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    [Nonempty B] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (U : G →* Matrix.unitaryGroup A ℂ) (V : G →* Matrix.unitaryGroup B ℂ) (hU : IsOneDesign U)
    (N : WildeQIT.QChannel A B) :
    (∀ g, (telePOVM U g).PosSemidef) ∧ ∑ g, telePOVM U g = 1 ∧
    ∀ ρ : Matrix A A ℂ, WildeQIT.IsDensityOperator ρ →
      ∑ g, (V g : Matrix B B ℂ)ᴴ * telePost U g ρ (choiState N) * (V g : Matrix B B ℂ) =
        twirlMap N U V ρ := by sorry

end AmortizedEnt
