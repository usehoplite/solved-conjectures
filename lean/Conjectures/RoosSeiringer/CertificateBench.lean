module
import Conjectures.RoosSeiringer.CertificateArithmetic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024
namespace RoosSeiringer.Certificate.Bench
open RoosSeiringer.Certificate

def h (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1)
def o (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / (2 * (j : ℚ) + 1)
def a (k : ℕ) : ℚ := ((k : ℚ) - 1) / (2 * (k : ℚ) - 1)
def b (k : ℕ) : ℚ := 1 - (2 * (k : ℚ) - 1) * o k / ((k : ℚ) * (2 * (k : ℚ) + 1)) - 2 * h k / (2 * (k : ℚ) + 1)
structure State where
  term : Interval
  even : Interval
  odd : Interval

def ev (x : ℚ) : ℕ → State
  | 0 => ⟨Interval.one, Interval.zero, Interval.zero⟩
  | k+1 =>
    let prev := ev x k
    let t := prev.term.scale (4*x*x/((2*(k:ℚ)+1)*(2*(k:ℚ)+2)))
    let ea := t.scale (a (k+1))
    let ob := t.scale (b (k+1))
    if (k+1)%2 = 0 then ⟨t, prev.even.add ea, prev.odd.add ob⟩
    else ⟨t, prev.even.sub ea, prev.odd.sub ob⟩

def piI : Interval := ⟨(Interval.ofRat (314159265358979323846/10^20)).lo,
  (Interval.ofRat (314159265358979323847/10^20)).hi⟩
def fi (x : ℚ) : Interval :=
  let v := ev x 160
  ((piI.mul v.even).add (v.odd.scale x)).scale (1/4)

example : (fi (4135/4096)).lo - 2^256 =
  5974193572526162980882267080851686002428721454134791797606601008978201409450117441383753952541966504669143838347503 := by
  decide +kernel
end RoosSeiringer.Certificate.Bench
