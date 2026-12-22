import Std

/- Integer lemmas for Extensions of the cyclic construction.
   All edge counts involving halves are doubled. The graph inequalities
   giving the inputs to these lemmas are proved in the manuscript. -/
namespace Cyclic
set_option maxHeartbeats 1000000

def step (x : Int) := x*(x-1)

theorem consecutive (x : Int) : 0 ≤ step x ∧ (step x = 0 → x = 0 ∨ x = 1) := by
  unfold step
  by_cases h : x < 0
  · have hi := Int.mul_pos (show 0 < -x by omega) (show 0 < -(x-1) by omega)
    rw [Int.neg_mul_neg] at hi
    omega
  by_cases h2 : 1 < x
  · have hi := Int.mul_pos (show 0 < x by omega) (show 0 < x-1 by omega)
    omega
  have hh : x = 0 ∨ x = 1 := by omega
  rcases hh with rfl | rfl <;> decide

theorem square (x : Int) : 0 ≤ x*x ∧ (x*x = 0 → x = 0) := by
  have h := (consecutive x).1
  have h' := (consecutive (-x)).1
  unfold step at *
  grind

def twiceM (m : Int) := 5*m*m-m

theorem family (m p q : Int) :
    2*(m*m + m*(m-q) + p*q) + 2*step m - step p - step (m-q)
      = twiceM m - step (p-q) := by unfold twiceM step; grind

-- Twice the deficit, using the stated upper bound on cross edges and
-- the sum of squares of named weights plus the remaining mass.
def lowerBound (m cross weight : Int) := 2*m*m - m - 2*cross + weight

theorem first (m a b c : Int) (hb : b ≤ m) :
    let D := lowerBound m ((m-a)*c+m*a+m*b) (a*a+b*b+c*c+3*m-a-b-c)
    0 ≤ D ∧ (D = 0 → b = m ∧ (a+c = m ∨ a+c = m+1)) := by
  have h : lowerBound m ((m-a)*c+m*a+m*b) (a*a+b*b+c*c+3*m-a-b-c) =
      step (b-m) + step (a+c-m) := by unfold lowerBound step; grind
  have := consecutive (b-m)
  have hu := consecutive (a+c-m)
  dsimp only
  omega

def secondExpr (m b c t z w r : Int) :=
  (b-m+z)*(b-m+z) + (w-z)*(w-z) + 2*w*r + step (c-t) +
  z*(2*t-z-1) + (m-b-w)

theorem secondIdentity (m a b c z w r : Int) :
    lowerBound m (a*z+(m-a)*c+m*a-w*r+(m-z)*b+z*w)
      (a*a+b*b+c*c+z*z+w*w+3*m-a-b-c-z-w) =
    secondExpr m b c (m-a) z w r := by unfold lowerBound secondExpr step; grind

theorem second (m b c t z w r : Int)
    (ht : 0 ≤ t) (hz : 1 ≤ z) (hc : z ≤ c) (hm : c+z ≤ m)
    (hw : 0 ≤ w) (hb : b+w ≤ m) (hr : 0 ≤ r) (hr' : m-2*t ≤ r) :
    0 ≤ secondExpr m b c t z w r ∧
    (secondExpr m b c t z w r = 0 →
      (m = 2 ∧ t = 1 ∧ z = 1 ∧ w = 1 ∧ b = 1 ∧ c = 1) ∨
      (t = 0 ∧ z = 1 ∧ w = 0 ∧ c = 1 ∧ (b = m ∨ b = m-1))) := by
  have hs := square (b-m+z)
  have hwz := square (w-z)
  have hct := consecutive (c-t)
  unfold secondExpr
  by_cases h : z ≤ t
  · have hp := Int.mul_nonneg hw hr
    have hq := Int.mul_le_mul_of_nonneg_right hz (show 0 ≤ 2*t-z-1 by omega)
    have he : (w-z)*(w-z) = 0 → r ≤ w*r := by
      intro e
      have h1 : 1 ≤ w := by omega
      simpa using Int.mul_le_mul_of_nonneg_right h1 hr
    rw [Int.mul_assoc]
    simp only [Int.one_mul] at hq
    omega
  have hi : step (c-t) + z*(2*t-z-1) =
      t*(t+1)-2*z + (c-z)*(c+z-2*t-1) := by unfold step; grind
  have hdiff := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c+z-2*t-1 by omega)
    (show 0 ≤ c-z by omega)
  have htt := (consecutive t).1
  unfold step at htt
  by_cases h0 : w = 0
  · subst w
    have h1 : 1 ≤ (b-m+z)*(b-m+z)+(m-b) := by omega
    have h2 := square (z-1)
    have H : (0-z)*(0-z) = (z-1)*(z-1)+2*z-1 := by grind
    have HH : t*(t+1) = t*(t-1)+2*t := by grind
    simp only [Int.mul_one] at hdiff
    simp only [Int.mul_zero, Int.zero_mul]
    -- With z=1 the first square plus m-b costs one exactly at b=m,m-1.
    have hx := consecutive (m-b)
    have he : z = 1 → (b-m+z)*(b-m+z)+(m-b) = step (m-b)+1 := by
      intro hh; rw [hh]; unfold step; grind
    have low : (z-1)*(z-1) + 2*t + (c-z) + ((b-m+z)*(b-m+z) + (m-b)-1)
        ≤ (b-m+z)*(b-m+z) + (0-z)*(0-z) + 0 + step (c-t) +
          z*(2*t-z-1) + (m-b-0) := by omega
    constructor
    · omega
    intro eqq
    have eqz : z = 1 := by omega
    have hv := he eqz
    have hv' : step (m-b) = 0 := by omega
    have hd := hx.2 hv'
    right
    refine ⟨?_, eqz, trivial, ?_, ?_⟩ <;> omega
  · have hp := Int.mul_le_mul_of_nonneg_right (show 1 ≤ w by omega) hr
    grind

def thirdExpr (m a b c t u v z : Int) :=
  2*t*(a-u) + (a-z)*(a-z) + (t-c)*(t-c) + (b-t-u)*(b-t-u)
    + 2*c*(b-v) + (m-b) + (m-c-z) - (a+u)

theorem thirdIdentity (m a b c u v z : Int) :
    lowerBound m (a*z+(m-a)*c+b*u+(m-b)*a+m*b-c*(b-v))
      (a*a+u*u+b*b+c*c+z*z+3*m-a-u-b-c-z) =
    thirdExpr m a b c (m-a) u v z := by unfold lowerBound thirdExpr; grind

theorem third (m a b c t u v z : Int)
    (hm : m = a+t) (hu : 1 ≤ u) (ha : u ≤ a) (ht : u ≤ t)
    (hv : 1 ≤ v) (hb : v ≤ b) (hb' : b+v ≤ m)
    (hz : 1 ≤ z) (hc : z ≤ c) (hc' : c+z ≤ m) :
    0 ≤ thirdExpr m a b c t u v z ∧
    (thirdExpr m a b c t u v z = 0 → m = 2 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
  have h0 := (square (b-t-u)).1
  have h1 := (square (a-z)).1
  have h2 := (square (t-c)).1
  have h3 := Int.mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ b-v by omega)
  unfold thirdExpr
  by_cases h : u < a
  · have hp := Int.mul_nonneg (show 0 ≤ 2*u-1 by omega) (show 0 ≤ a-u-1 by omega)
    have hq := Int.mul_le_mul_of_nonneg_left (show 1 ≤ a-u by omega)
      (show 0 ≤ t-u by omega)
    have hx : 1 ≤ (t-u)+(a-z)*(a-z) := by have := square (a-z); omega
    grind
  have he : u = a := by omega
  subst u
  by_cases hsmall : 2*b ≤ m
  · have hs := consecutive (m-b)
    unfold step at hs
    have hi : (b-t-a)*(b-t-a) = (m-b)*(m-b-1)+(m-b) := by grind
    simp only [Int.sub_self, Int.mul_zero]
    rw [Int.mul_assoc 2 c]
    omega
  · have hp := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b-v by omega)
      (show 0 ≤ c by omega)
    grind

-- The deleted transversal removes this many link edges at most.
theorem deletion (m k : Int) :
    2*(twiceM m - twiceM (m-1)) - (step (k+1)-step k) =
      2*(4*(m-k) + 3*(2*m+k) - 6) := by unfold twiceM step; grind

theorem pairMaximum (k : Int) :
    step (k+1) - 2*k = step k := by unfold step; grind

-- Sharpness of the two-vertex profile and the balanced three-vertex increment.
theorem witness (m k : Int) :
    twiceM m - step (-k) + twiceM m + 2*(2*m+k) =
      2*(5*m*m+m) - step k := by unfold twiceM step; grind

def twiceT (m : Int) := 5*m*m*m-3*m*m

theorem increment (m : Int) :
    twiceT (m+1) - twiceT m = 3*twiceM m + 12*m + 2 := by
  unfold twiceT twiceM
  grind

def cost (s : Int) := if s < 0 then 0 else step (s+1)

theorem pairSlack (s a b : Int) (h : cost s ≤ 2*(a+b)) :
    0 ≤ a+b-2*s+1 ∧ (a+b-2*s+1 ≤ 1 → 0 ≤ s) ∧
    (a+b-2*s+1 = 0 → (s = 1 ∨ s = 2) ∧ cost s = 2*(a+b)) := by
  unfold cost at *
  split
  · omega
  · have he : step (s+1)-2*(2*s-1) = step (s-1) := by unfold step; grind
    have h' := consecutive (s-1)
    omega

theorem rounding (a b c p q r : Int)
    (hp : cost p ≤ 2*(a+b)) (hq : cost q ≤ 2*(a+c)) (hr : cost r ≤ 2*(b+c)) :
    p+q+r ≤ a+b+c+1 ∧
    (p+q+r = a+b+c+1 →
      0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
      ((a+b-2*p+1 = 0 ∧ a+c-2*q+1 = 0) ∨
       (a+b-2*p+1 = 0 ∧ b+c-2*r+1 = 0) ∨
       (a+c-2*q+1 = 0 ∧ b+c-2*r+1 = 0))) := by
  have h1 := pairSlack _ _ _ hp
  have h2 := pairSlack _ _ _ hq
  have h3 := pairSlack _ _ _ hr
  omega

#print axioms family
#print axioms first
#print axioms secondIdentity
#print axioms second
#print axioms thirdIdentity
#print axioms third
#print axioms deletion
#print axioms pairMaximum
#print axioms witness
#print axioms increment
#print axioms pairSlack
#print axioms rounding
end Cyclic
