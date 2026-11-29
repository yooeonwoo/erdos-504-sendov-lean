module

public import Erdos504Sendov.DyadicLower
public import Erdos504Sendov.DyadicUpper

@[expose] public section

namespace Erdos504
open Real

theorem erdos_504 {n : ℕ} (hn : 3 ≤ n) :
    minimaxAngle (2 ^ n) = (1 - 1 / (n : ℝ)) * π :=
  le_antisymm (dyadic_upper hn) (dyadic_lower hn)

end Erdos504
