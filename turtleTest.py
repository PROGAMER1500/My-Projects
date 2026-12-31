import turtle_vk as turtle
import math as m
import time
turtle.speed(0)
turtle.hideturtle()
def polygon(sides, radius, direction, position_x, position_y):
    vertices = [[],[]]
    for i in range(sides+1):
        vertices[0].append(m.sin(m.radians(360/sides*i+direction))*radius+position_x);vertices[1].append(m.cos(m.radians(360/sides*i+direction))*radius+position_y)
    return vertices
vertices = polygon(100, 100, 0, 0, 0)
while True:
    turtle.tracer(0,0)
    turtle.penup()
    time.sleep(1/60)
    for i in range(len(vertices[1])):
        turtle.goto(vertices[0][i],vertices[1][i])
        turtle.pendown()
    turtle.update()
    turtle.textinput("Hello","Hello")