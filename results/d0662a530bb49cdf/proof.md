import Std

namespace Odd19Raw
def Raw (a b c d e : Int) : Prop :=
  (((1)*d + (-1)*e) = 0) ∨ (((1)*d) = 0) ∨ (((1)*d + (1)*e) = 0) ∨ (((1)*c + (-1)*d) = 0) ∨ (((1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*c + (-1)*d + (2)*e) = 0) ∨ (((1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*c + (1)*d) = 0) ∨ (((2)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-2)*c + (1)*d) = 0) ∨ (((1)*b + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*b + (-1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*b + (-1)*c + (1)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*b + (-1)*c + (2)*d) = 0) ∨ (((1)*b + (-2)*d + (1)*e) = 0) ∨ (((1)*b + (-1)*d) = 0) ∨ (((1)*b + (-1)*d + (2)*e) = 0) ∨ (((1)*b + (1)*d + (-2)*e) = 0) ∨ (((1)*b + (1)*d) = 0) ∨ (((1)*b + (2)*d + (-1)*e) = 0) ∨ (((1)*b + (1)*c + (-2)*d) = 0) ∨ (((1)*b + (1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((1)*b + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*b + (2)*c + (-1)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (1)*d) = 0) ∨ (((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*d) = 0) ∨ (((1)*a + (-1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (-2)*e) = 0) ∨ (((1)*a + (-1)*b) = 0) ∨ (((1)*a + (-1)*b + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*d) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (1)*c + (1)*d) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*d) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((1)*a + (-1)*b + (2)*c) = 0) ∨ (((1)*a + (-2)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (-1)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (-1)*c + (2)*d) = 0) ∨ (((1)*a + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (-1)*e) = 0) ∨ (((1)*a) = 0) ∨ (((1)*a + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*c + (-2)*d) = 0) ∨ (((1)*a + (1)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*c + (-2)*e) = 0) ∨ (((1)*a + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*c) = 0) ∨ (((1)*a + (2)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (2)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*c + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*c + (2)*d) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*d) = 0) ∨ (((1)*a + (1)*b + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (-2)*e) = 0) ∨ (((1)*a + (1)*b) = 0) ∨ (((1)*a + (1)*b + (2)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*d) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (1)*c + (1)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*d) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*d + (2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c + (-2)*e) = 0) ∨ (((1)*a + (1)*b + (2)*c) = 0) ∨ (((2)*a + (-1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (-1)*d) = 0) ∨ (((2)*a + (-1)*b + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*d) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (-2)*e) = 0) ∨ (((2)*a + (-1)*b + (1)*c) = 0) ∨ (((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (-1)*b + (2)*c + (-1)*e) = 0) ∨ (((2)*a + (-1)*c + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (-1)*c + (1)*d) = 0) ∨ (((2)*a + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*c + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (1)*c + (1)*d) = 0) ∨ (((2)*a + (2)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (2)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*d + (-2)*e) = 0) ∨ (((2)*a + (1)*b + (1)*d) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-1)*d + (1)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c + (-2)*e) = 0) ∨ (((2)*a + (1)*b + (1)*c) = 0) ∨ (((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*d) = 0) ∨ (((2)*a + (1)*b + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (-2)*e) = 0) ∨ (((3)*a + (-1)*b) = 0) ∨ (((3)*a + (-1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (-1)*b + (2)*c) = 0) ∨ (((3)*a + (-1)*e) = 0) ∨ (((3)*a + (1)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*c) = 0) ∨ (((3)*a + (2)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (-2)*e) = 0) ∨ (((3)*a + (1)*b) = 0) ∨ (((3)*a + (1)*b + (1)*c + (-1)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c + (-2)*e) = 0) ∨ (((3)*a + (1)*b + (2)*c) = 0)

private theorem raw0 (a b c d e : Int) (h : ((1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inl h

private theorem raw1 (a b c d e : Int) (h : ((1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inl h)

private theorem raw2 (a b c d e : Int) (h : ((1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inl h))

private theorem raw3 (a b c d e : Int) (h : ((1)*c + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inl h)))

private theorem raw4 (a b c d e : Int) (h : ((1)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private theorem raw5 (a b c d e : Int) (h : ((1)*c + (-1)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

private theorem raw6 (a b c d e : Int) (h : ((1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

private theorem raw7 (a b c d e : Int) (h : ((1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

private theorem raw8 (a b c d e : Int) (h : ((2)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))

private theorem raw9 (a b c d e : Int) (h : ((2)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))

private theorem raw10 (a b c d e : Int) (h : ((1)*b + (-2)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))

private theorem raw11 (a b c d e : Int) (h : ((1)*b + (-2)*c + (2)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))

private theorem raw12 (a b c d e : Int) (h : ((1)*b + (-1)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))

private theorem raw13 (a b c d e : Int) (h : ((1)*b + (-1)*c + (1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))

private theorem raw14 (a b c d e : Int) (h : ((1)*b + (-1)*c + (1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))

private theorem raw15 (a b c d e : Int) (h : ((1)*b + (-1)*c + (2)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))

private theorem raw16 (a b c d e : Int) (h : ((1)*b + (-1)*c + (2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))

private theorem raw17 (a b c d e : Int) (h : ((1)*b + (-2)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))

private theorem raw18 (a b c d e : Int) (h : ((1)*b + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))

private theorem raw19 (a b c d e : Int) (h : ((1)*b + (-1)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))

private theorem raw20 (a b c d e : Int) (h : ((1)*b + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))

private theorem raw21 (a b c d e : Int) (h : ((1)*b + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))

private theorem raw22 (a b c d e : Int) (h : ((1)*b + (2)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))

private theorem raw23 (a b c d e : Int) (h : ((1)*b + (1)*c + (-2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))

private theorem raw24 (a b c d e : Int) (h : ((1)*b + (1)*c + (-2)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))

private theorem raw25 (a b c d e : Int) (h : ((1)*b + (1)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))

private theorem raw26 (a b c d e : Int) (h : ((1)*b + (1)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))

private theorem raw27 (a b c d e : Int) (h : ((1)*b + (1)*c + (1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))

private theorem raw28 (a b c d e : Int) (h : ((1)*b + (2)*c + (-2)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))

private theorem raw29 (a b c d e : Int) (h : ((1)*b + (2)*c + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))

private theorem raw30 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-2)*c + (2)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))

private theorem raw31 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-2)*c + (2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))

private theorem raw32 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))

private theorem raw33 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*c + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))

private theorem raw34 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))

private theorem raw35 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))

private theorem raw36 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*c + (2)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))

private theorem raw37 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))

private theorem raw38 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-2)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))

private theorem raw39 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))

private theorem raw40 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))

private theorem raw41 (a b c d e : Int) (h : ((1)*a + (-1)*b + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))

private theorem raw42 (a b c d e : Int) (h : ((1)*a + (-1)*b) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))

private theorem raw43 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))

private theorem raw44 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))

private theorem raw45 (a b c d e : Int) (h : ((1)*a + (-1)*b + (1)*c + (-2)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))

private theorem raw46 (a b c d e : Int) (h : ((1)*a + (-1)*b + (1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw47 (a b c d e : Int) (h : ((1)*a + (-1)*b + (1)*c + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw48 (a b c d e : Int) (h : ((1)*a + (-1)*b + (1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw49 (a b c d e : Int) (h : ((1)*a + (-1)*b + (1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw50 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*c + (-2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw51 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*c + (-2)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw52 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw53 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw54 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw55 (a b c d e : Int) (h : ((1)*a + (-1)*b + (2)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw56 (a b c d e : Int) (h : ((1)*a + (-2)*c + (2)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw57 (a b c d e : Int) (h : ((1)*a + (-1)*c + (2)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw58 (a b c d e : Int) (h : ((1)*a + (-1)*c + (2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw59 (a b c d e : Int) (h : ((1)*a + (-2)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw60 (a b c d e : Int) (h : ((1)*a + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw61 (a b c d e : Int) (h : ((1)*a) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw62 (a b c d e : Int) (h : ((1)*a + (2)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw63 (a b c d e : Int) (h : ((1)*a + (1)*c + (-2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw64 (a b c d e : Int) (h : ((1)*a + (1)*c + (-2)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw65 (a b c d e : Int) (h : ((1)*a + (1)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw66 (a b c d e : Int) (h : ((1)*a + (1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw67 (a b c d e : Int) (h : ((1)*a + (1)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw68 (a b c d e : Int) (h : ((1)*a + (2)*c + (-2)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw69 (a b c d e : Int) (h : ((1)*a + (2)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw70 (a b c d e : Int) (h : ((1)*a + (1)*b + (-2)*c + (2)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw71 (a b c d e : Int) (h : ((1)*a + (1)*b + (-2)*c + (2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw72 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw73 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*c + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw74 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw75 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw76 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*c + (2)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw77 (a b c d e : Int) (h : ((1)*a + (1)*b + (-2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw78 (a b c d e : Int) (h : ((1)*a + (1)*b + (-2)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw79 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw80 (a b c d e : Int) (h : ((1)*a + (1)*b + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw81 (a b c d e : Int) (h : ((1)*a + (1)*b + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw82 (a b c d e : Int) (h : ((1)*a + (1)*b) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw83 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw84 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw85 (a b c d e : Int) (h : ((1)*a + (1)*b + (1)*c + (-2)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw86 (a b c d e : Int) (h : ((1)*a + (1)*b + (1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw87 (a b c d e : Int) (h : ((1)*a + (1)*b + (1)*c + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw88 (a b c d e : Int) (h : ((1)*a + (1)*b + (1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw89 (a b c d e : Int) (h : ((1)*a + (1)*b + (1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw90 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*c + (-2)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw91 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*c + (-2)*d + (2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw92 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw93 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw94 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw95 (a b c d e : Int) (h : ((1)*a + (1)*b + (2)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw96 (a b c d e : Int) (h : ((2)*a + (-1)*b + (-1)*c + (1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw97 (a b c d e : Int) (h : ((2)*a + (-1)*b + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw98 (a b c d e : Int) (h : ((2)*a + (-1)*b + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw99 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw100 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw101 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw102 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw103 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw104 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw105 (a b c d e : Int) (h : ((2)*a + (-1)*b + (1)*c + (1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw106 (a b c d e : Int) (h : ((2)*a + (-1)*b + (2)*c + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw107 (a b c d e : Int) (h : ((2)*a + (-1)*b + (2)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw108 (a b c d e : Int) (h : ((2)*a + (-1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw109 (a b c d e : Int) (h : ((2)*a + (-1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw110 (a b c d e : Int) (h : ((2)*a + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw111 (a b c d e : Int) (h : ((2)*a + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw112 (a b c d e : Int) (h : ((2)*a + (1)*c + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw113 (a b c d e : Int) (h : ((2)*a + (1)*c + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw114 (a b c d e : Int) (h : ((2)*a + (2)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw115 (a b c d e : Int) (h : ((2)*a + (2)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw116 (a b c d e : Int) (h : ((2)*a + (1)*b + (-1)*c + (1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw117 (a b c d e : Int) (h : ((2)*a + (1)*b + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw118 (a b c d e : Int) (h : ((2)*a + (1)*b + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw119 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*d + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw120 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw121 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*c + (-1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw122 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*c + (-1)*d + (1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw123 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw124 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw125 (a b c d e : Int) (h : ((2)*a + (1)*b + (1)*c + (1)*d + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw126 (a b c d e : Int) (h : ((2)*a + (1)*b + (2)*c + (-1)*d) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw127 (a b c d e : Int) (h : ((2)*a + (1)*b + (2)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw128 (a b c d e : Int) (h : ((3)*a + (-1)*b + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw129 (a b c d e : Int) (h : ((3)*a + (-1)*b) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw130 (a b c d e : Int) (h : ((3)*a + (-1)*b + (1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw131 (a b c d e : Int) (h : ((3)*a + (-1)*b + (2)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw132 (a b c d e : Int) (h : ((3)*a + (-1)*b + (2)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw133 (a b c d e : Int) (h : ((3)*a + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw134 (a b c d e : Int) (h : ((3)*a + (1)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw135 (a b c d e : Int) (h : ((3)*a + (1)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw136 (a b c d e : Int) (h : ((3)*a + (2)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw137 (a b c d e : Int) (h : ((3)*a + (1)*b + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw138 (a b c d e : Int) (h : ((3)*a + (1)*b) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw139 (a b c d e : Int) (h : ((3)*a + (1)*b + (1)*c + (-1)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw140 (a b c d e : Int) (h : ((3)*a + (1)*b + (2)*c + (-2)*e) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem raw141 (a b c d e : Int) (h : ((3)*a + (1)*b + (2)*c) = 0) : Raw a b c d e :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def Ternary (k : Int) : Prop := k = -1 ∨ k = 0 ∨ k = 1
def count (k : Int) : Nat := if k=0 then 0 else 1

private theorem case0 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (-1) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (-1) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (-1)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw141
    clear hs
    omega
  · simp [count] at hs
  · apply raw91
    clear hs
    omega
  · simp [count] at hs
  · apply raw87
    clear hs
    omega
  · simp [count] at hs
  · apply raw84
    clear hs
    omega
  · simp [count] at hs
  · apply raw41
    clear hs
    omega
  · simp [count] at hs
  · apply raw126
    clear hs
    omega
  · simp [count] at hs
  · apply raw125
    clear hs
    omega
  · simp [count] at hs
  · apply raw26
    clear hs
    omega
  · simp [count] at hs
  · apply raw21
    clear hs
    omega
  · simp [count] at hs
  · apply raw140
    clear hs
    omega
  · simp [count] at hs
  · apply raw90
    clear hs
    omega
  · simp [count] at hs
  · apply raw86
    clear hs
    omega
  · simp [count] at hs
  · apply raw83
    clear hs
    omega
  · simp [count] at hs
  · apply raw42
    clear hs
    omega

private theorem case1 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (-1) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (-1) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (-1)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw122
    clear hs
    omega
  · simp [count] at hs
  · apply raw120
    clear hs
    omega
  · simp [count] at hs
  · apply raw19
    clear hs
    omega
  · simp [count] at hs
  · apply raw14
    clear hs
    omega
  · simp [count] at hs
  · apply raw139
    clear hs
    omega
  · simp [count] at hs
  · apply raw85
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw76
    clear hs
    omega
  · simp [count] at hs
  · apply raw46
    clear hs
    omega
  · simp [count] at hs
  · apply raw121
    clear hs
    omega
  · simp [count] at hs
  · apply raw119
    clear hs
    omega
  · simp [count] at hs
  · apply raw18
    clear hs
    omega
  · simp [count] at hs
  · apply raw13
    clear hs
    omega
  · simp [count] at hs

private theorem case2 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (-1) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (-1) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (-1)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw138
    clear hs
    omega
  · simp [count] at hs
  · apply raw78
    clear hs
    omega
  · simp [count] at hs
  · apply raw73
    clear hs
    omega
  · simp [count] at hs
  · apply raw71
    clear hs
    omega
  · simp [count] at hs
  · apply raw54
    clear hs
    omega
  · simp [count] at hs
  · apply raw117
    clear hs
    omega
  · simp [count] at hs
  · apply raw116
    clear hs
    omega
  · simp [count] at hs
  · apply raw12
    clear hs
    omega
  · simp [count] at hs
  · apply raw10
    clear hs
    omega
  · simp [count] at hs
  · apply raw137
    clear hs
    omega
  · simp [count] at hs
  · apply raw77
    clear hs
    omega
  · simp [count] at hs
  · apply raw72
    clear hs
    omega
  · simp [count] at hs
  · apply raw70
    clear hs
    omega
  · simp [count] at hs
  · apply raw55
    clear hs
    omega

private theorem case3 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (0) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (0) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (0)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw115
    clear hs
    omega
  · simp [count] at hs
  · apply raw113
    clear hs
    omega
  · simp [count] at hs
  · apply raw5
    clear hs
    omega
  · simp [count] at hs
  · apply raw2
    clear hs
    omega
  · simp [count] at hs
  · apply raw136
    clear hs
    omega
  · simp [count] at hs
  · apply raw68
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw62
    clear hs
    omega
  · simp [count] at hs
  · apply raw60
    clear hs
    omega
  · simp [count] at hs
  · apply raw114
    clear hs
    omega
  · simp [count] at hs
  · apply raw112
    clear hs
    omega
  · simp [count] at hs
  · apply raw3
    clear hs
    omega
  · simp [count] at hs
  · apply raw0
    clear hs
    omega
  · simp [count] at hs

private theorem case4 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (0) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (0) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (0)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw135
    clear hs
    omega
  · simp [count] at hs
  · apply raw64
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw58
    clear hs
    omega
  · simp [count] at hs
  · apply raw65
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw134
    clear hs
    omega
  · simp [count] at hs
  · apply raw63
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw57
    clear hs
    omega
  · simp [count] at hs
  · apply raw67
    clear hs
    omega

private theorem case5 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (0) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (0) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (0)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw111
    clear hs
    omega
  · simp [count] at hs
  · apply raw109
    clear hs
    omega
  · simp [count] at hs
  · apply raw6
    clear hs
    omega
  · simp [count] at hs
  · apply raw8
    clear hs
    omega
  · simp [count] at hs
  · apply raw133
    clear hs
    omega
  · simp [count] at hs
  · apply raw59
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw56
    clear hs
    omega
  · simp [count] at hs
  · apply raw69
    clear hs
    omega
  · simp [count] at hs
  · apply raw110
    clear hs
    omega
  · simp [count] at hs
  · apply raw108
    clear hs
    omega
  · simp [count] at hs
  · apply raw7
    clear hs
    omega
  · simp [count] at hs
  · apply raw9
    clear hs
    omega
  · simp [count] at hs

private theorem case6 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (1) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (1) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (1)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw132
    clear hs
    omega
  · simp [count] at hs
  · apply raw51
    clear hs
    omega
  · simp [count] at hs
  · apply raw47
    clear hs
    omega
  · simp [count] at hs
  · apply raw44
    clear hs
    omega
  · simp [count] at hs
  · apply raw81
    clear hs
    omega
  · simp [count] at hs
  · apply raw106
    clear hs
    omega
  · simp [count] at hs
  · apply raw105
    clear hs
    omega
  · simp [count] at hs
  · apply raw13
    clear hs
    omega
  · simp [count] at hs
  · apply raw18
    clear hs
    omega
  · simp [count] at hs
  · apply raw131
    clear hs
    omega
  · simp [count] at hs
  · apply raw50
    clear hs
    omega
  · simp [count] at hs
  · apply raw46
    clear hs
    omega
  · simp [count] at hs
  · apply raw43
    clear hs
    omega
  · simp [count] at hs
  · apply raw82
    clear hs
    omega

private theorem case7 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (1) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (1) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (1)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw102
    clear hs
    omega
  · simp [count] at hs
  · apply raw100
    clear hs
    omega
  · simp [count] at hs
  · apply raw20
    clear hs
    omega
  · simp [count] at hs
  · apply raw25
    clear hs
    omega
  · simp [count] at hs
  · apply raw130
    clear hs
    omega
  · simp [count] at hs
  · apply raw45
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw36
    clear hs
    omega
  · simp [count] at hs
  · apply raw86
    clear hs
    omega
  · simp [count] at hs
  · apply raw101
    clear hs
    omega
  · simp [count] at hs
  · apply raw99
    clear hs
    omega
  · simp [count] at hs
  · apply raw21
    clear hs
    omega
  · simp [count] at hs
  · apply raw26
    clear hs
    omega
  · simp [count] at hs

private theorem case8 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (-1) + count (1) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (-1) + count (1) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (-1)*((1)*a) + (1)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw129
    clear hs
    omega
  · simp [count] at hs
  · apply raw38
    clear hs
    omega
  · simp [count] at hs
  · apply raw33
    clear hs
    omega
  · simp [count] at hs
  · apply raw31
    clear hs
    omega
  · simp [count] at hs
  · apply raw94
    clear hs
    omega
  · simp [count] at hs
  · apply raw97
    clear hs
    omega
  · simp [count] at hs
  · apply raw96
    clear hs
    omega
  · simp [count] at hs
  · apply raw27
    clear hs
    omega
  · simp [count] at hs
  · apply raw29
    clear hs
    omega
  · simp [count] at hs
  · apply raw128
    clear hs
    omega
  · simp [count] at hs
  · apply raw37
    clear hs
    omega
  · simp [count] at hs
  · apply raw32
    clear hs
    omega
  · simp [count] at hs
  · apply raw30
    clear hs
    omega
  · simp [count] at hs
  · apply raw95
    clear hs
    omega

private theorem case9 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (-1) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (-1) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (-1)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw93
    clear hs
    omega
  · simp [count] at hs
  · apply raw89
    clear hs
    omega
  · simp [count] at hs
  · apply raw34
    clear hs
    omega
  · simp [count] at hs
  · apply raw39
    clear hs
    omega
  · simp [count] at hs
  · apply raw127
    clear hs
    omega
  · simp [count] at hs
  · apply raw28
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw22
    clear hs
    omega
  · simp [count] at hs
  · apply raw98
    clear hs
    omega
  · simp [count] at hs
  · apply raw92
    clear hs
    omega
  · simp [count] at hs
  · apply raw88
    clear hs
    omega
  · simp [count] at hs
  · apply raw35
    clear hs
    omega
  · simp [count] at hs
  · apply raw40
    clear hs
    omega
  · simp [count] at hs

private theorem case10 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (-1) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (-1) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (-1)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw124
    clear hs
    omega
  · simp [count] at hs
  · apply raw24
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw16
    clear hs
    omega
  · simp [count] at hs
  · apply raw103
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw123
    clear hs
    omega
  · simp [count] at hs
  · apply raw23
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw15
    clear hs
    omega
  · simp [count] at hs
  · apply raw104
    clear hs
    omega

private theorem case11 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (-1) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (-1) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (-1)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw80
    clear hs
    omega
  · simp [count] at hs
  · apply raw75
    clear hs
    omega
  · simp [count] at hs
  · apply raw48
    clear hs
    omega
  · simp [count] at hs
  · apply raw52
    clear hs
    omega
  · simp [count] at hs
  · apply raw118
    clear hs
    omega
  · simp [count] at hs
  · apply raw17
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw11
    clear hs
    omega
  · simp [count] at hs
  · apply raw107
    clear hs
    omega
  · simp [count] at hs
  · apply raw79
    clear hs
    omega
  · simp [count] at hs
  · apply raw74
    clear hs
    omega
  · simp [count] at hs
  · apply raw49
    clear hs
    omega
  · simp [count] at hs
  · apply raw53
    clear hs
    omega
  · simp [count] at hs

private theorem case12 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (0) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (0) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (0)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw67
    clear hs
    omega
  · simp [count] at hs
  · apply raw4
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw1
    clear hs
    omega
  · simp [count] at hs
  · apply raw60
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw66
    clear hs
    omega
  · simp [count] at hs
  · apply raw3
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw0
    clear hs
    omega
  · simp [count] at hs
  · apply raw61
    clear hs
    omega

private theorem case13 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (0) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (0) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (0)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs

private theorem case14 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (0) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (0) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (0)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw61
    clear hs
    omega
  · simp [count] at hs
  · apply raw0
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw3
    clear hs
    omega
  · simp [count] at hs
  · apply raw66
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw60
    clear hs
    omega
  · simp [count] at hs
  · apply raw1
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw4
    clear hs
    omega
  · simp [count] at hs
  · apply raw67
    clear hs
    omega

private theorem case15 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (1) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (1) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (1)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw53
    clear hs
    omega
  · simp [count] at hs
  · apply raw49
    clear hs
    omega
  · simp [count] at hs
  · apply raw74
    clear hs
    omega
  · simp [count] at hs
  · apply raw79
    clear hs
    omega
  · simp [count] at hs
  · apply raw107
    clear hs
    omega
  · simp [count] at hs
  · apply raw11
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw17
    clear hs
    omega
  · simp [count] at hs
  · apply raw118
    clear hs
    omega
  · simp [count] at hs
  · apply raw52
    clear hs
    omega
  · simp [count] at hs
  · apply raw48
    clear hs
    omega
  · simp [count] at hs
  · apply raw75
    clear hs
    omega
  · simp [count] at hs
  · apply raw80
    clear hs
    omega
  · simp [count] at hs

private theorem case16 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (1) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (1) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (1)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw104
    clear hs
    omega
  · simp [count] at hs
  · apply raw15
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw23
    clear hs
    omega
  · simp [count] at hs
  · apply raw123
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw103
    clear hs
    omega
  · simp [count] at hs
  · apply raw16
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw24
    clear hs
    omega
  · simp [count] at hs
  · apply raw124
    clear hs
    omega

private theorem case17 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (0) + count (1) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (0) + count (1) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (0)*((1)*a) + (1)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw40
    clear hs
    omega
  · simp [count] at hs
  · apply raw35
    clear hs
    omega
  · simp [count] at hs
  · apply raw88
    clear hs
    omega
  · simp [count] at hs
  · apply raw92
    clear hs
    omega
  · simp [count] at hs
  · apply raw98
    clear hs
    omega
  · simp [count] at hs
  · apply raw22
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw28
    clear hs
    omega
  · simp [count] at hs
  · apply raw127
    clear hs
    omega
  · simp [count] at hs
  · apply raw39
    clear hs
    omega
  · simp [count] at hs
  · apply raw34
    clear hs
    omega
  · simp [count] at hs
  · apply raw89
    clear hs
    omega
  · simp [count] at hs
  · apply raw93
    clear hs
    omega
  · simp [count] at hs

private theorem case18 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (-1) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (-1) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (-1)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw95
    clear hs
    omega
  · simp [count] at hs
  · apply raw30
    clear hs
    omega
  · simp [count] at hs
  · apply raw32
    clear hs
    omega
  · simp [count] at hs
  · apply raw37
    clear hs
    omega
  · simp [count] at hs
  · apply raw128
    clear hs
    omega
  · simp [count] at hs
  · apply raw29
    clear hs
    omega
  · simp [count] at hs
  · apply raw27
    clear hs
    omega
  · simp [count] at hs
  · apply raw96
    clear hs
    omega
  · simp [count] at hs
  · apply raw97
    clear hs
    omega
  · simp [count] at hs
  · apply raw94
    clear hs
    omega
  · simp [count] at hs
  · apply raw31
    clear hs
    omega
  · simp [count] at hs
  · apply raw33
    clear hs
    omega
  · simp [count] at hs
  · apply raw38
    clear hs
    omega
  · simp [count] at hs
  · apply raw129
    clear hs
    omega

private theorem case19 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (-1) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (-1) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (-1)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw26
    clear hs
    omega
  · simp [count] at hs
  · apply raw21
    clear hs
    omega
  · simp [count] at hs
  · apply raw99
    clear hs
    omega
  · simp [count] at hs
  · apply raw101
    clear hs
    omega
  · simp [count] at hs
  · apply raw86
    clear hs
    omega
  · simp [count] at hs
  · apply raw36
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw45
    clear hs
    omega
  · simp [count] at hs
  · apply raw130
    clear hs
    omega
  · simp [count] at hs
  · apply raw25
    clear hs
    omega
  · simp [count] at hs
  · apply raw20
    clear hs
    omega
  · simp [count] at hs
  · apply raw100
    clear hs
    omega
  · simp [count] at hs
  · apply raw102
    clear hs
    omega
  · simp [count] at hs

private theorem case20 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (-1) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (-1) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (-1)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw82
    clear hs
    omega
  · simp [count] at hs
  · apply raw43
    clear hs
    omega
  · simp [count] at hs
  · apply raw46
    clear hs
    omega
  · simp [count] at hs
  · apply raw50
    clear hs
    omega
  · simp [count] at hs
  · apply raw131
    clear hs
    omega
  · simp [count] at hs
  · apply raw18
    clear hs
    omega
  · simp [count] at hs
  · apply raw13
    clear hs
    omega
  · simp [count] at hs
  · apply raw105
    clear hs
    omega
  · simp [count] at hs
  · apply raw106
    clear hs
    omega
  · simp [count] at hs
  · apply raw81
    clear hs
    omega
  · simp [count] at hs
  · apply raw44
    clear hs
    omega
  · simp [count] at hs
  · apply raw47
    clear hs
    omega
  · simp [count] at hs
  · apply raw51
    clear hs
    omega
  · simp [count] at hs
  · apply raw132
    clear hs
    omega

private theorem case21 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (0) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (0) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (0)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw9
    clear hs
    omega
  · simp [count] at hs
  · apply raw7
    clear hs
    omega
  · simp [count] at hs
  · apply raw108
    clear hs
    omega
  · simp [count] at hs
  · apply raw110
    clear hs
    omega
  · simp [count] at hs
  · apply raw69
    clear hs
    omega
  · simp [count] at hs
  · apply raw56
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw59
    clear hs
    omega
  · simp [count] at hs
  · apply raw133
    clear hs
    omega
  · simp [count] at hs
  · apply raw8
    clear hs
    omega
  · simp [count] at hs
  · apply raw6
    clear hs
    omega
  · simp [count] at hs
  · apply raw109
    clear hs
    omega
  · simp [count] at hs
  · apply raw111
    clear hs
    omega
  · simp [count] at hs

private theorem case22 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (0) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (0) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (0)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw67
    clear hs
    omega
  · simp [count] at hs
  · apply raw57
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw63
    clear hs
    omega
  · simp [count] at hs
  · apply raw134
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw65
    clear hs
    omega
  · simp [count] at hs
  · apply raw58
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw64
    clear hs
    omega
  · simp [count] at hs
  · apply raw135
    clear hs
    omega

private theorem case23 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (0) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (0) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (0)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw0
    clear hs
    omega
  · simp [count] at hs
  · apply raw3
    clear hs
    omega
  · simp [count] at hs
  · apply raw112
    clear hs
    omega
  · simp [count] at hs
  · apply raw114
    clear hs
    omega
  · simp [count] at hs
  · apply raw60
    clear hs
    omega
  · simp [count] at hs
  · apply raw62
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw68
    clear hs
    omega
  · simp [count] at hs
  · apply raw136
    clear hs
    omega
  · simp [count] at hs
  · apply raw2
    clear hs
    omega
  · simp [count] at hs
  · apply raw5
    clear hs
    omega
  · simp [count] at hs
  · apply raw113
    clear hs
    omega
  · simp [count] at hs
  · apply raw115
    clear hs
    omega
  · simp [count] at hs

private theorem case24 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (1) + count (-1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (1) + count (-1) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (1)*((1)*b) + (-1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw55
    clear hs
    omega
  · simp [count] at hs
  · apply raw70
    clear hs
    omega
  · simp [count] at hs
  · apply raw72
    clear hs
    omega
  · simp [count] at hs
  · apply raw77
    clear hs
    omega
  · simp [count] at hs
  · apply raw137
    clear hs
    omega
  · simp [count] at hs
  · apply raw10
    clear hs
    omega
  · simp [count] at hs
  · apply raw12
    clear hs
    omega
  · simp [count] at hs
  · apply raw116
    clear hs
    omega
  · simp [count] at hs
  · apply raw117
    clear hs
    omega
  · simp [count] at hs
  · apply raw54
    clear hs
    omega
  · simp [count] at hs
  · apply raw71
    clear hs
    omega
  · simp [count] at hs
  · apply raw73
    clear hs
    omega
  · simp [count] at hs
  · apply raw78
    clear hs
    omega
  · simp [count] at hs
  · apply raw138
    clear hs
    omega

private theorem case25 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (1) + count (0) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (1) + count (0) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (1)*((1)*b) + (0)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · simp [count] at hs
  · apply raw13
    clear hs
    omega
  · simp [count] at hs
  · apply raw18
    clear hs
    omega
  · simp [count] at hs
  · apply raw119
    clear hs
    omega
  · simp [count] at hs
  · apply raw121
    clear hs
    omega
  · simp [count] at hs
  · apply raw46
    clear hs
    omega
  · simp [count] at hs
  · apply raw76
    clear hs
    omega
  · simp [count] at hs
  · simp [count] at hs
  · simp [count] at hs
  · apply raw85
    clear hs
    omega
  · simp [count] at hs
  · apply raw139
    clear hs
    omega
  · simp [count] at hs
  · apply raw14
    clear hs
    omega
  · simp [count] at hs
  · apply raw19
    clear hs
    omega
  · simp [count] at hs
  · apply raw120
    clear hs
    omega
  · simp [count] at hs
  · apply raw122
    clear hs
    omega
  · simp [count] at hs

private theorem case26 (a b c d e : Int) (k3 k4 k5 : Int) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5) (hs : count (1) + count (1) + count (1) + count (k3) + count (k4) + count (k5) = 4 ∨ count (1) + count (1) + count (1) + count (k3) + count (k4) + count (k5) = 6) (he : (1)*((1)*a) + (1)*((1)*b) + (1)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;> rcases h5 with h5 | h5 | h5 <;> subst k3 <;> subst k4 <;> subst k5
  · apply raw42
    clear hs
    omega
  · simp [count] at hs
  · apply raw83
    clear hs
    omega
  · simp [count] at hs
  · apply raw86
    clear hs
    omega
  · simp [count] at hs
  · apply raw90
    clear hs
    omega
  · simp [count] at hs
  · apply raw140
    clear hs
    omega
  · simp [count] at hs
  · apply raw21
    clear hs
    omega
  · simp [count] at hs
  · apply raw26
    clear hs
    omega
  · simp [count] at hs
  · apply raw125
    clear hs
    omega
  · simp [count] at hs
  · apply raw126
    clear hs
    omega
  · simp [count] at hs
  · apply raw41
    clear hs
    omega
  · simp [count] at hs
  · apply raw84
    clear hs
    omega
  · simp [count] at hs
  · apply raw87
    clear hs
    omega
  · simp [count] at hs
  · apply raw91
    clear hs
    omega
  · simp [count] at hs
  · apply raw141
    clear hs
    omega

theorem odd19_root_raw (a b c d e : Int) (k0 k1 k2 k3 k4 k5 : Int)
(h0 : Ternary k0) (h1 : Ternary k1) (h2 : Ternary k2) (h3 : Ternary k3) (h4 : Ternary k4) (h5 : Ternary k5)
    (hs : count (k0) + count (k1) + count (k2) + count (k3) + count (k4) + count (k5) = 4 ∨ count (k0) + count (k1) + count (k2) + count (k3) + count (k4) + count (k5) = 6) (he : (k0)*((1)*a) + (k1)*((1)*b) + (k2)*((1)*c) + (k3)*((1)*e) + (k4)*((1)*a + (1)*c + (-1)*d) + (k5)*((1)*a + (1)*d + (-1)*e) = 0) : Raw a b c d e := by
  rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> subst k0 <;> subst k1 <;> subst k2
  · exact case0 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case1 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case2 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case3 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case4 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case5 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case6 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case7 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case8 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case9 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case10 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case11 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case12 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case13 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case14 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case15 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case16 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case17 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case18 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case19 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case20 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case21 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case22 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case23 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case24 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case25 a b c d e k3 k4 k5 h3 h4 h5 hs he
  · exact case26 a b c d e k3 k4 k5 h3 h4 h5 hs he
end Odd19Raw
