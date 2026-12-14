-- Prove2me | Theorems.hex_f2.hex_77.Thm_GaussRepeaterNoGo_tensor_power_ae_unique
-- name    : GaussRepeaterNoGo.tensor_power_ae_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:09:12.051204+00:00
-- url     : https://prove2.me/theorems/f277e0b5-1edf-589c-aba2-c8bef55f82ed
-- title:
--   Product inputs determine a block instrument on arbitrary entangled densities
-- statement:
--   Let $P$ and $Q$ be two realizations of the tensor power of the same continuous-record instrument $R$. Assume both are normalized completely positive instruments and agree with the product action of $R$ on product trace-class inputs. Then for every density operator $X$ on the entire block, $P_x(X)=Q_x(X)$ for almost every record $x$. The density may be entangled across the channel uses and can have infinite Fock support.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1, channel simulation and block coding with classical records

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo

theorem tensor_power_ae_unique {N K n : ℕ}
    {R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N)}
    {P Q : (Fin n → Fin K → ℝ) → OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N)}
    (hP : IsTensorPowerInstr R n P) (hQ : IsTensorPowerInstr R n Q)
    {X : OscillatorKernel (Fin n × Fin N)} (hX : IsDensity X) : ∀ᵐ x, P x X = Q x X := by sorry

end GaussRepeaterNoGo
