from test_super_ucap import run_super_test, min_U_super_packing, config_survives_s1_super

# First test Odd-n Oriented SF Delta+<=6 for d=3, 4, 5, 6!
print("==========================================================")
print("TESTING ODD-n ORIENTED SINK-FREE Delta+<=6 (e=0, Delta=6)")
print("==========================================================")
run_super_test("Odd-n Ori SF Delta+<=6, d+(v)=3 (delta>=3)", d=3, e=0, delta_min=3, Delta=6)
run_super_test("Odd-n Ori SF Delta+<=6, d+(v)=4 (delta>=4)", d=4, e=0, delta_min=4, Delta=6)
run_super_test("Odd-n Ori SF Delta+<=6, d+(v)=5 (delta>=5)", d=5, e=0, delta_min=5, Delta=6)
run_super_test("Odd-n Ori SF Delta+<=6, d+(v)=6 (delta>=6)", d=6, e=0, delta_min=6, Delta=6)
