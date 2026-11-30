-- Prove2me | Theorems.hex_f2.hex_18.Thm_QAlgorithms_Papers_Independent_Gap20_P19_rankTwoQubitClassification
-- name    : QAlgorithms.Papers.Independent.Gap20.P19.rankTwoQubitClassification
-- status  : Open
-- author  : @Goku
-- created : 2026-10-22T07:29:53.008769+00:00
-- url     : https://prove2.me/theorems/f21857fa-7947-44c2-8027-17878c98c491
-- title:
--   Theorem 5
-- statement:
--   All Hilbert spaces are finite dimensional, complex, and nonzero. A channel is completely positive and trace preserving on every operator. Write $r(\Phi)$ for its Choi rank, the minimum pure-environment dimension. Receiver and complementary channels are always obtained from the same isometry.
--
--   Write $\Phi(u,v)(\rho)=A_+\rho A_+^\dagger+A_-\rho A_-^\dagger$, where $A_+=\operatorname{diag}(\cos((v-u)/2),\cos((u+v)/2))$ and $A_-=\begin{pmatrix}0&\sin((u+v)/2)\\\sin((v-u)/2)&0\end{pmatrix}$. These normalized operators give the Bloch map (85); they correct the transposition in printed (39).
--
--   For a qubit channel $\Psi$ with $r(\Psi)=2$,
--   $$\Psi\text{ is degradable}\iff\exists u,v\in\mathbb R:\ |\sin v|\le|\cos u|\ \text{and }\Psi\simeq\Phi(u,v),$$
--   where $\simeq$ means independent unitary conjugations on input and output. Moreover, every $\Phi(u,v)$ with $|\sin v|\ge|\cos u|$ is antidegradable.
--
--   This gives the rank-two classification, including the equality boundary.
-- source:
--   The structure of degradable quantum channels, arXiv:0802.1360v2, PDF p. 14, Theorem 5

import Definitions.hex_68.hex_26.Def_QAlgorithms_Papers_Independent_Gap20_P19

noncomputable section

namespace QAlgorithms.Papers.Independent.Gap20.P19

open scoped BigOperators Matrix ComplexConjugate ComplexOrder Kronecker

open Filter Topology

open QAlgorithms.Papers.Independent.Information100.P67
  (IsIsometry receiverChannel complementaryChannel IsDegradable IsAntidegradable
   maximumCoherentInformation dilationPower)

open QAlgorithms.Papers.Independent.Claimed50.P48
  (MinimalDilation indexedKrausDilation arbitraryVectorComplement superopTensor tensorDilation)

open QAlgorithms.Papers.Independent.Claimed50.P24 (ChannelEB)

open QAlgorithms.Papers.Independent.Information100.P60 (wernerHolevo)

open QAlgorithms.Papers.Independent.Gap48.P36 (finWeyl WeylLabel)

open QAlgorithms.Papers.Independent.Information100.P69 (choi)

open QAlgorithms.Papers.Independent.Information100.P50 (matrixRange)

open QAlgorithms.Papers.Independent.Information100.P08 (IsPure)

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B C E F R K A2 B2 E2 : Type}

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype E] [DecidableEq E] [Nonempty E]

variable [Fintype F] [DecidableEq F] [Nonempty F]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype K] [DecidableEq K]

variable [Fintype A2] [DecidableEq A2] [Nonempty A2]

variable [Fintype B2] [DecidableEq B2] [Nonempty B2]

variable [Fintype E2] [DecidableEq E2] [Nonempty E2]

/-- Theorem 5, PDF p.14, with (39) corrected to the CPTP map (85).
Rank two is explicit; the antidegradability clause includes equality. -/
theorem rankTwoQubitClassification (Phi : Superop Bool Bool)
    (hPhi : IsChannel Phi) (hrank : (choi Phi).rank = 2) :
    ((∃ envSize : ℕ, ∃ witness : Matrix (_ × Fin envSize) _ ℂ, receiverChannel witness = Phi ∧ IsDegradable witness) ↔ ∃ u v : ℝ, |Real.sin v| ≤ |Real.cos u| ∧
      RectangularUnitaryConjugate Phi (rankTwoQubitMap u v)) ∧
    (∀ u v : ℝ, |Real.cos u| ≤ |Real.sin v| → (∃ envSize : ℕ, ∃ witness : Matrix (_ × Fin envSize) _ ℂ, receiverChannel witness = (rankTwoQubitMap u v) ∧ IsAntidegradable witness)) := by sorry

end QAlgorithms.Papers.Independent.Gap20.P19

end
