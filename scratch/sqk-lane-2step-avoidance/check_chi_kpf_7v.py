from fractions import Fraction
import itertools

# First, find all isomorphism classes of the 7,520 non-2-KP 7-tournaments!
# Even faster: enumerate in Python? 2^21 is 2M, too slow in pure Python.
# Let's generate representatives of ALL 7-vertex non-2-KP tournaments via a tiny C++ helper or
# directly check using a fast C++ program that dumps one representative per isomorphism class
# (Wait: there are only 456 isomorphism classes of 7-vertex tournaments TOTAL!)
print("Use C++ to dump non-2-KP 7-tournament classes, then solve exact LP in Python.")
